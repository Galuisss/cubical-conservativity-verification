universe u

namespace GlueDiagonal

variable (U : Type u) (El : U → Type u)
variable (code : Type u → U) (beta : ∀ A, El (code A) = A)

abbrev H (A : Type u) := (A → U) → U
abbrev V := (a : U) → (H U (El a) → El a) → H U (El a)

def pack (h : H U (V U El)) : V U El :=
  fun a f p => h (fun x => p (f (x a f)))

def atCode {A : Type u} (e : A = V U El) (g : (H U A → A) → H U A) : H U (V U El) :=
  (cast (congrArg (fun X => (H U X → X) → H U X) e) g) (pack U El)

theorem atCode_beta {A : Type u} (e : A = V U El)
    (k : V U El → (H U A → A) → H U A) (h : H U (V U El)) (p : V U El → U) :
    atCode U El e (fun f q => h (fun x => q (f (k x f)))) p =
    h (fun x => p (pack U El (atCode U El e (k x)))) := by
  subst A
  rfl

def read (x : V U El) : H U (V U El) :=
  atCode U El (beta (V U El)) (x (code (V U El)))

def shift (x : V U El) : V U El :=
  pack U El (read U El code beta x)

theorem read_pack (h : H U (V U El)) (p : V U El → U) :
    read U El code beta (pack U El h) p = h (fun x => p (shift U El code beta x)) :=
  atCode_beta U El (beta (V U El)) (fun x => x (code (V U El))) h p

def Closed (p : V U El → U) :=
  (x : V U El) → El (read U El code beta x p) → El (p x)

def root : V U El := pack U El (fun p => code (Closed U El code beta p))

def D (x : V U El) :=
  (p : V U El → U) → El (read U El code beta x p) → El (p (shift U El code beta x))

def ind (p : V U El → U) (c : Closed U El code beta p) : El (p (root U El code beta)) := by
  apply c
  unfold root
  rw [read_pack, beta]
  intro x a
  apply c
  unfold shift
  rw [read_pack]
  exact a

def base : D U El code beta (root U El code beta) := by
  intro p a
  apply ind U El code beta (fun x => p (shift U El code beta x))
  unfold root at a
  rw [read_pack, beta] at a
  exact a

def step (x : V U El) (h : D U El code beta x) : D U El code beta (shift U El code beta x) := by
  intro p a
  apply h (fun y => p (shift U El code beta y))
  unfold shift at a
  rw [read_pack] at a
  exact a

def allTypes (B : Type u) : B := by
  let δ := fun x => code (D U El code beta x → B)
  have c : Closed U El code beta δ := by
    intro x k
    change El (code (D U El code beta x → B))
    rw [beta]
    intro h
    have bad := h δ k
    unfold δ at bad
    rw [beta] at bad
    exact bad (step U El code beta x h)
  have bad := ind U El code beta δ c
  unfold δ at bad
  rw [beta] at bad
  exact bad (base U El code beta)

include beta in
theorem impossible : False :=
  nomatch allTypes U El code beta PEmpty

#print axioms impossible

end GlueDiagonal
