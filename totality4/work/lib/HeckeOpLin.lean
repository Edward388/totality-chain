/-
  lib/HeckeOpLin.lean — T46 shared library (G1482d1, agent1 T51): linearity and locality of the Hecke operators.

    T_zero, T_add, T_smul, T_sum   T_n is linear in the sequence (sums over lists included)
    T_congr     0 < x, 0 < n: T_n a (x) only reads a at positive arguments
    S_congr     0 < x, 0 < p: S_r (HeckePowS) only reads a at positive arguments
    hkr_congr   the same for HeckePowOp.hkr
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpMul
import lib.HeckePowS

namespace LibHeckeOpLin
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeRelSplit LibHeckeOpMul LibHeckePowS

variable {R : Type} (K : CRing R)

theorem sum_czero (c : Nat → R) : ∀ l : List Nat, sum (toSemi K) (fun d => K.mul (c d) K.zero) l = K.zero
  | [] => rfl
  | d :: l => by
    show K.add (K.mul (c d) K.zero) (sum (toSemi K) (fun d => K.mul (c d) K.zero) l) = K.zero
    rw [sum_czero c l]
    generalize c d = C
    lib_ring

theorem T_zero (c : Nat → R) (n x : Nat) : T K c n (fun _ => K.zero) x = K.zero :=
  sum_czero K c _

theorem T_add (c : Nat → R) (n : Nat) (f g : Nat → R) (x : Nat) :
    T K c n (fun y => K.add (f y) (g y)) x = K.add (T K c n f x) (T K c n g x) := by
  show sum (toSemi K) (fun d => K.mul (c d) (K.add (f (cof x d * cof n d)) (g (cof x d * cof n d)))) (divs (fgcd x n))
    = K.add (sum (toSemi K) (fun d => K.mul (c d) (f (cof x d * cof n d))) (divs (fgcd x n)))
        (sum (toSemi K) (fun d => K.mul (c d) (g (cof x d * cof n d))) (divs (fgcd x n)))
  refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
  exact sum_ext (toSemi K) _ _ (fun d => by
    show _ = K.add (K.mul (c d) (f (cof x d * cof n d))) (K.mul (c d) (g (cof x d * cof n d)))
    generalize c d = C
    generalize f (cof x d * cof n d) = F
    generalize g (cof x d * cof n d) = G
    lib_ring) _

theorem T_smul (c : Nat → R) (n : Nat) (s : R) (f : Nat → R) (x : Nat) :
    T K c n (fun y => K.mul s (f y)) x = K.mul s (T K c n f x) := by
  show sum (toSemi K) (fun d => K.mul (c d) (K.mul s (f (cof x d * cof n d)))) (divs (fgcd x n))
    = K.mul s (sum (toSemi K) (fun d => K.mul (c d) (f (cof x d * cof n d))) (divs (fgcd x n)))
  refine Eq.trans ?_ (mul_sum (toSemi K) s _ _).symm
  exact sum_ext (toSemi K) _ _ (fun d => by
    show _ = K.mul s (K.mul (c d) (f (cof x d * cof n d)))
    generalize c d = C
    generalize f (cof x d * cof n d) = F
    lib_ring) _

theorem T_sum {A : Type} (c : Nat → R) (n : Nat) (F : A → Nat → R) (x : Nat) :
    ∀ l : List A, T K c n (fun y => sum (toSemi K) (fun i => F i y) l) x = sum (toSemi K) (fun i => T K c n (F i) x) l
  | [] => T_zero K c n x
  | i :: l => by
    show T K c n (fun y => K.add (F i y) (sum (toSemi K) (fun i => F i y) l)) x
      = K.add (T K c n (F i) x) (sum (toSemi K) (fun i => T K c n (F i) x) l)
    rw [T_add, T_sum c n F x l]

theorem T_congr (c : Nat → R) {n x : Nat} (hn : 0 < n) (hx : 0 < x) (f g : Nat → R) (h : ∀ y, 0 < y → f y = g y) :
    T K c n f x = T K c n g x :=
  sum_ext_mem (toSemi K) _ _ _ (fun d hd => by
    obtain ⟨p1, q1⟩ := mem_divs hd
    show K.mul (c d) (f (cof x d * cof n d)) = K.mul (c d) (g (cof x d * cof n d))
    rw [h _ (Nat.mul_pos (cof_pos hx p1 (dvd_trans' q1 (fgcd_dvd_left x n)))
      (cof_pos hn p1 (dvd_trans' q1 (fgcd_dvd_right x n))))])

theorem S_congr {p : Nat} (hp : 0 < p) (c : R) (f g : Nat → R) (h : ∀ y, 0 < y → f y = g y) :
    ∀ r x, 0 < x → S K p c f r x = S K p c g r x
  | 0, x, hx => h x hx
  | r + 1, x, hx => by
    show K.add (f (x * p ^ (r + 1))) (cond (Nat.beq (md p x) 0) (K.mul c (S K p c f r (dv p x))) K.zero)
      = K.add (g (x * p ^ (r + 1))) (cond (Nat.beq (md p x) 0) (K.mul c (S K p c g r (dv p x))) K.zero)
    rw [h _ (Nat.mul_pos hx (LibPrimePow.pow_pos hp (r + 1)))]
    cases e : md p x with
    | succ k => rfl
    | zero =>
      obtain ⟨q, hq⟩ := dvd_of_md_zero e
      have hu := md_unique (n := p) (a := x) (q := q) (r := 0) hp (by rw [hq]; rfl)
      have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hq; rw [hq] at hx; exact Nat.lt_irrefl 0 hx)
      rw [hu.2, S_congr hp c f g h r q hq0]

theorem hkr_congr {p : Nat} (hp : 0 < p) (c : R) (f g : Nat → R) (h : ∀ y, 0 < y → f y = g y) (r : Nat) {x : Nat}
    (hx : 0 < x) : LibHeckePowOp.hkr K p c r f x = LibHeckePowOp.hkr K p c r g x := by
  rw [← S_hkr K hp, ← S_hkr K hp, S_congr K hp c f g h r x hx]

end LibHeckeOpLin

#print axioms LibHeckeOpLin.sum_czero
#print axioms LibHeckeOpLin.T_zero
#print axioms LibHeckeOpLin.T_add
#print axioms LibHeckeOpLin.T_smul
#print axioms LibHeckeOpLin.T_sum
#print axioms LibHeckeOpLin.T_congr
#print axioms LibHeckeOpLin.S_congr
#print axioms LibHeckeOpLin.hkr_congr
