{-# OPTIONS --safe --cubical #-}
module GlueLevels where

open import Agda.Primitive.Cubical using (i0; isOneEmpty; Partial)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; prim^unglue; _≃_)

data Empty : Set where

e : Partial i0 (Empty ≃ Set)
e = isOneEmpty {A = λ _ → Empty ≃ Set}

U : Set
U = primGlue Set {φ = i0} (λ _ → Empty) e

code : Set → U
code A = prim^glue {A = Set} {φ = i0} {T = λ _ → Empty}
                   {e = e} (isOneEmpty {A = λ _ → Empty}) A

El : U → Set
El x = prim^unglue {A = Set} {φ = i0} {T = λ _ → Empty} {e = e} x

P H : Set → Set
P A = A → U
H A = P A → U

V : Set
V = (a : U) → (H (El a) → El a) → H (El a)

pack : H V → V
pack t a f p = t (λ x → p (f (x a f)))

unpack : V → H V
unpack x = x (code V) pack

s : V → V
s x = pack (unpack x)

Closed : P V → Set
Closed p = (x : V) → El (unpack x p) → El (p x)

w : V
w = pack (λ p → code (Closed p))

ind : (p : P V) → Closed p → El (p w)
ind p c = c w (λ x → c (s x))

D : V → Set
D x = (p : P V) → El (unpack x p) → El (p (s x))

step : (x : V) → D x → D (s x)
step x h p = h (λ y → p (s y))

base : D w
base p = ind (λ y → p (s y))

all : (B : Set) → B
all B = ind δ proof base
  where
  δ : P V
  δ x = code (D x → B)

  proof : Closed δ
  proof x k h = h δ k (step x h)

impossible : Empty
impossible = all Empty
