namespace CubeSite

inductive T where
  | low | star | high
  deriving DecidableEq

open T

def meet : T → T → T
  | low, _ | _, low => low
  | high, high => high
  | _, _ => star

def rev : T → T
  | low => high
  | high => low
  | star => star

def join (x y : T) := rev (meet (rev x) (rev y))

def info (x y : T) := x = star ∨ x = y
instance : DecidableRel info := fun x y => by unfold info; infer_instance

theorem lattice (x y z : T) :
    meet low x = low ∧ meet high x = x ∧
    join low x = x ∧ join high x = high ∧
    meet x x = x ∧ join x x = x ∧
    meet x y = meet y x ∧ join x y = join y x ∧
    meet x (join x y) = x ∧ join x (meet x y) = x ∧
    meet (meet x y) z = meet x (meet y z) ∧
    join (join x y) z = join x (join y z) ∧
    meet x (join y z) = join (meet x y) (meet x z) ∧
    join x (meet y z) = meet (join x y) (join x z) ∧
    rev (rev x) = x ∧ rev (meet x y) = join (rev x) (rev y) ∧
    rev (join x y) = meet (rev x) (rev y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem monotone (x y z w : T) :
    info x y → info z w →
    info (rev x) (rev y) ∧ info (meet x z) (meet y w) ∧ info (join x z) (join y w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

inductive Dim (A : Type) where
  | zero | one | var (a : A)
  | neg (r : Dim A)
  | cap (r s : Dim A)
  | cup (r s : Dim A)

variable {A P : Type}

def edge : Bool → T
  | false => low
  | true => high

def eval (v : A → T) : Dim A → T
  | .zero => low
  | .one => high
  | .var a => v a
  | .neg r => rev (eval v r)
  | .cap r s => meet (eval v r) (eval v s)
  | .cup r s => join (eval v r) (eval v s)

def endpoint (v : A → Bool → Prop) : Dim A → Bool → Prop
  | .zero, b => b = false
  | .one, b => b = true
  | .var a, b => v a b
  | .neg r, b => endpoint v r (!b)
  | .cap r s, false => endpoint v r false ∨ endpoint v s false
  | .cap r s, true => endpoint v r true ∧ endpoint v s true
  | .cup r s, false => endpoint v r false ∧ endpoint v s false
  | .cup r s, true => endpoint v r true ∨ endpoint v s true

theorem atPoint (v : A → T) (r : Dim A) (b : Bool) :
    endpoint (fun a e => v a = edge e) r b ↔ eval v r = edge b := by
  induction r generalizing b with
  | zero | one => cases b <;> simp [endpoint, eval, edge]
  | var a => exact Iff.rfl
  | neg r hr =>
    rw [endpoint, hr, eval]
    cases eval v r <;> cases b <;> decide
  | cap r s hr hs | cup r s hr hs =>
    cases b <;> simp only [endpoint, hr, hs, eval] <;>
      cases eval v r <;> cases eval v s <;> decide

theorem eval_info (v w : A → T) (h : ∀ a, info (v a) (w a)) (r : Dim A) :
    info (eval v r) (eval w r) := by
  induction r with
  | zero | one => exact Or.inr rfl
  | var a => exact h a
  | neg r hr => exact (monotone _ _ _ _ hr hr).1
  | cap r s hr hs => exact (monotone _ _ _ _ hr hs).2.1
  | cup r s hr hs => exact (monotone _ _ _ _ hr hs).2.2

theorem atRoot (o : P) (f : P → T) (h : ∀ x, info (f o) (f x)) (b : Bool) :
    (∀ x, f x = edge b) ↔ f o = edge b := by
  refine ⟨fun H => H o, fun H x => ?_⟩
  rcases h x with a|a
  · rw [H] at a
    cases b <;> contradiction
  · exact a.symm.trans H

theorem faces (o : P) (v : P → A → T) (h : ∀ x a, info (v o a) (v x a))
    (r : Dim A) (b : Bool) :
    endpoint (fun a e => ∀ x, v x a = edge e) r b ↔
    ∀ x, eval (v x) r = edge b := by
  rw [atRoot o _ (fun x => eval_info _ _ (h x) r), ← atPoint]
  induction r generalizing b with
  | zero | one => exact Iff.rfl
  | var a => exact atRoot o (fun x => v x a) (fun x => h x a) b
  | neg r hr => exact hr (!b)
  | cap r s hr hs | cup r s hr hs => cases b <;> simp only [endpoint, hr, hs]

inductive Face (A : Type) where
  | bot | top | atom (a : A) (b : Bool)
  | cap (p q : Face A)
  | cup (p q : Face A)

def holds (v : A → T) : Face A → Prop
  | .bot => False
  | .top => True
  | .atom a b => v a = edge b
  | .cap p q => holds v p ∧ holds v q
  | .cup p q => holds v p ∨ holds v q

def delete : Face (Option A) → Face A
  | .bot => .bot
  | .top => .top
  | .atom none _ => .bot
  | .atom (some a) b => .atom a b
  | .cap p q => .cap (delete p) (delete q)
  | .cup p q => .cup (delete p) (delete q)

def extend (v : A → T) (x : T) : Option A → T
  | none => x
  | some a => v a

theorem atStar (v : A → T) (p : Face (Option A)) :
    holds v (delete p) ↔ holds (extend v star) p := by
  induction p with
  | atom a b => cases a <;> cases b <;> simp [delete, holds, extend, edge]
  | cap p q hp hq | cup p q hp hq => simp only [delete, holds, hp, hq]
  | _ => exact Iff.rfl

theorem allFaces (v : A → T) (p : Face (Option A)) :
    holds v (delete p) ↔ ∀ x : T, holds (extend v x) p := by
  refine ⟨fun hp x => ?_, fun h => (atStar v p).mpr (h star)⟩
  induction p with
  | bot => exact False.elim hp
  | top => exact True.intro
  | atom a b => cases a with
    | none => exact False.elim hp
    | some a => exact hp
  | cap p q ip iq => exact ⟨ip hp.1, iq hp.2⟩
  | cup p q ip iq => exact Or.imp ip iq hp

def valid (v : P → A → T) : Face A → Prop
  | .bot => False
  | .top => True
  | .atom a b => ∀ x, v x a = edge b
  | .cap p q => valid v p ∧ valid v q
  | .cup p q => valid v p ∨ valid v q

theorem rootEval (o : P) (v : P → A → T) (h : ∀ x a, info (v o a) (v x a))
    (p : Face A) : valid v p ↔ holds (v o) p := by
  induction p with
  | bot | top => exact Iff.rfl
  | atom a b => exact atRoot o (fun x => v x a) (fun x => h x a) b
  | cap p q ip iq => exact and_congr ip iq
  | cup p q ip iq => exact or_congr ip iq

theorem cylinder (o : P) (v : P → A → T) (h : ∀ x a, info (v o a) (v x a))
    (p : Face (Option A)) :
    valid v (delete p) ↔ valid (fun z : P × T => extend (v z.1) z.2) p := by
  have h' : ∀ z : P × T, ∀ a : Option A, info (extend (v o) star a)
        (extend (v z.1) z.2 a) := by
    intro z a
    cases a with
    | none => exact Or.inl rfl
    | some a => exact h z.1 a
  exact (rootEval o v h _).trans ((atStar _ p).trans
    (rootEval (o, star) (fun z : P × T => extend (v z.1) z.2) h' p).symm)

theorem noIntervalForall (F : (T → T) → T)
    (openRule : ∀ a b, F (fun i => join i (meet a (rev b))) = meet a (rev b))
    (diagonal : ∀ a, F (fun i => join i (meet a (rev a))) = low) : False := by
  have impossible : star = low := (openRule star star).symm.trans (diagonal star)
  contradiction

#print axioms lattice
#print axioms monotone
#print axioms faces
#print axioms allFaces
#print axioms cylinder
#print axioms noIntervalForall
end CubeSite
