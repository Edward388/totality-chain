/-
  ym/TailSq — T45, G68: the bond-moving coefficients are sums of Cauchy squares of the tails.
  cg (j+1) (s+1) n = cg j s n + dl (j+s+2) n gives
    c_n(x0 :: Y) = c_n(Y) + ((x0 :: Y) ⋆ (x0 :: Y))_n,
  hence c_n(X) = Σ_i (T_i ⋆ T_i)_n over the tails T_i of X (the rows of the Hankel matrix x_{i+a}).
  Lean 4 core only, no axioms.
-/
import ym.TopShift
import ym.RingZ

namespace TailSq

open YMChain SU2Haar SU2Char Fusion MigdalCone

variable {R : Type} (K : DetChain.CRing R)

/-- Cauchy square of a list at index n -/
def sqc (X : List R) (n : Nat) : R := dot K 0 X (fun j => dot K 0 X (fun s => cN K (dl (j + s) n)))

theorem dot_fadd (f g : Nat → R) : ∀ (p : List R) (m : Nat),
    dot K m p (fun i => K.add (f i) (g i)) = K.add (dot K m p f) (dot K m p g)
  | [], _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | c :: p, m => by
    show K.add (K.mul c (K.add (f m) (g m))) (dot K (m + 1) p (fun i => K.add (f i) (g i)))
      = K.add (K.add (K.mul c (f m)) (dot K (m + 1) p f)) (K.add (K.mul c (g m)) (dot K (m + 1) p g))
    rw [dot_fadd f g p (m + 1)]; lib_ring

theorem dot_one (f : Nat → R) (p : List R) : dot K 1 p f = dot K 0 p (fun i => f (i + 1)) := by
  have h := TopShift.dot_off K f p 0 1
  rw [Nat.zero_add] at h
  exact h

/-- expansion of a double sum over x0 :: Y -/
theorem expand (x0 : R) (Y : List R) (F : Nat → Nat → R) :
    dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => F j s))
      = K.add (K.mul x0 (K.add (K.mul x0 (F 0 0)) (dot K 0 Y (fun s => F 0 (s + 1)))))
          (dot K 0 Y (fun j => K.add (K.mul x0 (F (j + 1) 0)) (dot K 0 Y (fun s => F (j + 1) (s + 1))))) := by
  show K.add (K.mul x0 (K.add (K.mul x0 (F 0 0)) (dot K 1 Y (fun s => F 0 s))))
      (dot K 1 Y (fun j => K.add (K.mul x0 (F j 0)) (dot K 1 Y (fun s => F j s)))) = _
  rw [dot_one K (fun s => F 0 s) Y, dot_one K (fun j => K.add (K.mul x0 (F j 0)) (dot K 1 Y (fun s => F j s))) Y]
  apply congrArg (K.add _)
  apply SU2Char.dot_ext K
  intro j
  show K.add (K.mul x0 (F (j + 1) 0)) (dot K 1 Y (fun s => F (j + 1) s)) = _
  rw [dot_one K (fun s => F (j + 1) s) Y]

/-- **one tail step**: c_n(x0 :: Y) = c_n(Y) + ((x0 :: Y) ⋆ (x0 :: Y))_n -/
theorem cgc_cons (x0 : R) (Y : List R) (n : Nat) :
    cgc K (x0 :: Y) (x0 :: Y) n = K.add (cgc K Y Y n) (sqc K (x0 :: Y) n) := by
  unfold cgc sqc
  rw [expand K x0 Y (fun j s => cN K (cg j s n)), expand K x0 Y (fun j s => cN K (dl (j + s) n))]
  have i1 : dot K 0 Y (fun s => cN K (cg 0 (s + 1) n)) = dot K 0 Y (fun s => cN K (dl (0 + (s + 1)) n)) := by
    apply SU2Char.dot_ext K; intro s; rw [Nat.zero_add]; rfl
  have i2 : ∀ j, dot K 0 Y (fun s => cN K (cg (j + 1) (s + 1) n))
      = K.add (dot K 0 Y (fun s => cN K (cg j s n))) (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) n))) := by
    intro j
    rw [← dot_fadd K]
    apply SU2Char.dot_ext K; intro s
    show cN K (cg j s n + dl (s + j + 2) n) = K.add (cN K (cg j s n)) (cN K (dl (j + 1 + (s + 1)) n))
    rw [show j + 1 + (s + 1) = s + j + 2 by lib_nat]
    exact RingZ.castN_add K _ _
  rw [i1]
  have i3 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (cg (j + 1) 0 n))) (dot K 0 Y (fun s => cN K (cg (j + 1) (s + 1) n))))
      = K.add (dot K 0 Y (fun j => dot K 0 Y (fun s => cN K (cg j s n))))
          (dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (j + 1 + 0) n))) (dot K 0 Y (fun s => cN K (dl (j + 1 + (s + 1)) n))))) := by
    rw [← dot_fadd K]
    apply SU2Char.dot_ext K; intro j
    rw [i2 j]
    show K.add (K.mul x0 (cN K (dl (j + 1) n))) (K.add _ _) = K.add _ (K.add (K.mul x0 (cN K (dl (j + 1) n))) _)
    lib_ring
  rw [i3]
  show K.add (K.mul x0 (K.add (K.mul x0 (cN K (dl 0 n))) _)) _ = K.add _ (K.add (K.mul x0 (K.add (K.mul x0 (cN K (dl 0 n))) _)) _)
  lib_ring

end TailSq

#print axioms TailSq.dot_fadd
#print axioms TailSq.dot_one
#print axioms TailSq.expand
#print axioms TailSq.cgc_cons
