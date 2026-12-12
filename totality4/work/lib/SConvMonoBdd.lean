/-
  lib/SConvMonoBdd.lean — T46 shared library: limits of monotone bounded sequences (ordered field).
    mono_le                 x increasing ⇒ x_n ≤ x_{n+j}
    lim_ge_terms            x increasing, x_n → L ⇒ x_n ≤ L + e for every e > 0 (and ¬¬ x_n ≤ L)
    lim_le_bound            x_n ≤ B for all n, x_n → L ⇒ ¬¬ L ≤ B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvOrder
import lib.SConvSubseq

namespace LibSConvMonoBdd
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvOrder LibSConvSubseq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem mono_le {x : Nat → R} (hm : ∀ n, le K P (x n) (x (n + 1))) (n : Nat) : ∀ j, le K P (x n) (x (n + j))
  | 0 => le_refl K P _
  | j + 1 => le_trans K P (mono_le hm n j) (hm (n + j))

include F in
theorem lim_ge_terms {x : Nat → R} {L : R} (hm : ∀ n, le K P (x n) (x (n + 1))) (hx : SConv K P (kSp K P) x L)
    (n : Nat) : (∀ e, PosE K P e → P.nn (K.add (sub K L (x n)) e)) ∧ ¬ ¬ le K P (x n) L := by
  have hs : SConv K P (kSp K P) (fun j => x (j + n)) L := sconv_shift K P (kSp K P) n hx
  have hle : ∀ j, le K P (x n) (x (j + n)) := fun j => by
    have t := mono_le K P hm n j
    rw [Nat.add_comm n j] at t
    exact t
  exact ⟨sconv_le_approx K P F (sconv_const K P (kSp K P) (x n)) hs hle,
    sconv_le_lim K P F (sconv_const K P (kSp K P) (x n)) hs hle⟩

include F in
theorem lim_le_bound {x : Nat → R} {L B : R} (hB : ∀ n, le K P (x n) B) (hx : SConv K P (kSp K P) x L) :
    ¬ ¬ le K P L B :=
  sconv_le_lim K P F hx (sconv_const K P (kSp K P) B) hB

end LibSConvMonoBdd

#print axioms LibSConvMonoBdd.mono_le
#print axioms LibSConvMonoBdd.lim_ge_terms
#print axioms LibSConvMonoBdd.lim_le_bound
