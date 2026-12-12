/-
  lib/CsSnLim.lean — T46 shared library: bounds that hold for every partial sum pass to the limits
  (ordered field, 1 ≠ 0); the cosine and sine limits are 3-Lipschitz on |x| ≤ 1 up to any e > 0.
    lim_close               |a_n − b_n| ≤ c for all n, a_n → A, b_n → B ⇒ |A − B| ≤ c + e
    cs_lim_lip, sn_lim_lip  cs x n → C, cs y n → C′ (|x|, |y| ≤ 1, |x − y| ≤ d) ⇒ |C − C′| ≤ 3d + e  (sine alike)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SinCosLip
import lib.SeqCont

namespace LibCsSnLim
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibSinCosLip

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F in
theorem lim_close {a b : Nat → R} {A B c : R} (hab : ∀ n, Close K P c (a n) (b n))
    (ha : SConv K P (kSp K P) a A) (hb : SConv K P (kSp K P) b B) :
    ∀ e, PosE K P e → Close K P (K.add c e) A B := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := hb _ hh
  have c1 : Close K P (half K P F e) (a (N1 + N2)) A := h1 (N1 + N2) (Nat.le_add_right N1 N2)
  have c2 : Close K P (half K P F e) (b (N1 + N2)) B := h2 (N1 + N2) (Nat.le_add_left N2 N1)
  have t := close_tri K P (close_tri K P (close_symm K P c1) (hab (N1 + N2))) c2
  have q := half_add K P F he
  rw [show K.add (K.add (half K P F e) c) (half K P F e) = K.add c e by lib_lc K [q] [K.one]] at t
  exact t

include F h10 in
theorem cs_lim_lip {x y d C C' : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (hC : SConv K P (kSp K P) (cs K P F x) C) (hC' : SConv K P (kSp K P) (cs K P F y) C') :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) C C' :=
  lim_close K P F (fun n => cs_lip K P F h10 hx hy hd n) hC hC'

include F h10 in
theorem sn_lim_lip {x y d S S' : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (hS : SConv K P (kSp K P) (sn K P F x) S) (hS' : SConv K P (kSp K P) (sn K P F y) S') :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) S S' :=
  lim_close K P F (fun n => sn_lip K P F h10 hx hy hd n) hS hS'

end LibCsSnLim

#print axioms LibCsSnLim.lim_close
#print axioms LibCsSnLim.cs_lim_lip
#print axioms LibCsSnLim.sn_lim_lip
