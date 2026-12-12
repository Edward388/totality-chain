/-
  lib/ASym2PosAll.lean — T46 shared library (G2696, for agent1 (Landau-type positivity of L(Sym² f)ζ(s−1), every n)):
    cv_two_zero     f(i+2) = 0 for all i  ⇒  (f ∗ g)(a+2) = f(0) g(a+2) + f(1) g(a+1)
    sym2_id_dpow    (Sym² ⋆ id)(d^0) = 1,  (Sym² ⋆ id)(d^(a+1)) = 0
    nn_mul          NN x, NN y ⇒ NN (x y)
    sym2_pos_all    class number one, every n > 0:  Σ_{m | n} a_{Sym² f}(m) · (n/m) ≥ 0
    sym2_pos_all7, sym2_pos_all163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymSuppAll
import lib.ARSPos

namespace LibASym2PosAll
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibARSPos LibARSGlobal

theorem cv_two_zero (f g : Nat → Int) (hf : ∀ i, f (i + 2) = 0) (a : Nat) :
    cv intR f g (a + 2) = f 0 * g (a + 2) + f 1 * g (a + 1) := by
  rw [LibASymOddSupp.cv_two, cv_head a _ _ (fun i => hf (i + 1))]
  show f 0 * g (a + 2) + f 1 * g (a + 1) + f (0 + 2) * g a = _
  rw [hf 0]; generalize f 0 * g (a + 2) = A; generalize f 1 * g (a + 1) = B; generalize g a = C; lib_int

theorem sym2_id_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) :
    dconv intR (gEf k e 0 1) idN ((e + 1) ^ 0) = 1 ∧ ∀ a, dconv intR (gEf k e 0 1) idN ((e + 1) ^ (a + 1)) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have ev : ∀ m, cv intR (fun t => gEf k e 0 1 ((e + 1) ^ t)) (fun t => idN ((e + 1) ^ t)) m =
      cv intR (fun t => poly2 1 0 t * (((e + 1) ^ t : Nat) : Int)) (fun t => (((e + 1) ^ t : Nat) : Int)) m := fun m =>
    cv_ext intR m _ _ _ _ (fun t => sym2_dpow k e h1d hp hn hK t) (fun _ => rfl)
  refine ⟨?_, fun a => ?_⟩
  · rw [dconv_pow intR hdP, ev]; rfl
  · rw [dconv_pow intR hdP, ev]
    cases a with
    | zero =>
      show poly2 1 0 0 * (((e + 1) ^ 0 : Nat) : Int) * (((e + 1) ^ (0 + 1) : Nat) : Int) +
        (poly2 1 0 (0 + 1) * (((e + 1) ^ (0 + 1) : Nat) : Int) * (((e + 1) ^ 0 : Nat) : Int)) = 0
      show (1 : Int) * 1 * (((e + 1) ^ (0 + 1) : Nat) : Int) + (-1 * (((e + 1) ^ (0 + 1) : Nat) : Int) * 1) = 0
      generalize (((e + 1) ^ (0 + 1) : Nat) : Int) = X; lib_int
    | succ a =>
      rw [cv_two_zero _ _ (fun i => by
        show poly2 1 0 (i + 2) * (((e + 1) ^ (i + 2) : Nat) : Int) = 0
        have hz : poly2 1 0 (i + 2) = 0 := by cases i with | zero => rfl | succ i => rfl
        rw [hz]; generalize (((e + 1) ^ (i + 2) : Nat) : Int) = X; lib_int)]
      show (1 : Int) * 1 * ((((e + 1) ^ (a + 1) : Nat) : Int) * ((e + 1 : Nat) : Int)) +
        (-1 * (((e + 1) ^ 0 * (e + 1) : Nat) : Int)) * (((e + 1) ^ (a + 1) : Nat) : Int) = 0
      show (1 : Int) * 1 * ((((e + 1) ^ (a + 1) : Nat) : Int) * ((e + 1 : Nat) : Int)) +
        (-1 * ((1 : Int) * ((e + 1 : Nat) : Int))) * (((e + 1) ^ (a + 1) : Nat) : Int) = 0
      generalize (((e + 1) ^ (a + 1) : Nat) : Int) = X; generalize ((e + 1 : Nat) : Int) = D; lib_int

theorem nn_mul {x y : Int} (hx : NN x) (hy : NN y) : NN (x * y) := by
  obtain ⟨A, hA⟩ := hx; obtain ⟨B, hB⟩ := hy
  exact ⟨A * B, by rw [hA, hB]; rfl⟩

/-- **Landau-type positivity of L(Sym² f)ζ(s − 1) at every n.** -/
theorem sym2_pos_all (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 ≠ e + 1)
    (n : Nat) (hn0 : 0 < n) : NN (dconv intR (gEf k e 0 1) idN n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  obtain ⟨a, m, hnm, hd⟩ := LibPrimePow.split_q hdP n n (Nat.le_refl n) hn0
  have hm : 0 < m := by
    cases m with
    | zero => rw [hnm, Nat.mul_zero] at hn0; exact absurd hn0 (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  have hc : Cop ((e + 1) ^ a) m := LibPrimePow.cop_pow hdP hd a
  rw [hnm, dconv_mult intR _ _ (gEf_mult k e hK hMJ 1 0) idN_mult _ m (LibMobiusPow.pw_pos (Nat.succ_pos e) a) hm hc]
  refine nn_mul ?_ (sym2_pos k e h1d hp hn hpm hK hE hM hMJ hDich h2 m hm hd)
  obtain ⟨d0, d1⟩ := sym2_id_dpow k e h1d hp hn hK
  cases a with
  | zero => rw [d0]; exact ⟨1, rfl⟩
  | succ a => rw [d1 a]; exact ⟨0, rfl⟩

open LibNormAll in
theorem sym2_pos_all7 (n : Nat) (hn0 : 0 < n) : NN (dconv intR (gEf 0 6 0 1) idN n) :=
  sym2_pos_all 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7
    (by decide) n hn0

theorem sym2_pos_all163 (n : Nat) (hn0 : 0 < n) : NN (dconv intR (gEf 39 162 0 1) idN n) :=
  sym2_pos_all 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163
    amultJ163 (dich_Kodd 19 LibRepClassOne.rep163) (by decide) n hn0

end LibASym2PosAll

#print axioms LibASym2PosAll.cv_two_zero
#print axioms LibASym2PosAll.sym2_id_dpow
#print axioms LibASym2PosAll.nn_mul
#print axioms LibASym2PosAll.sym2_pos_all
#print axioms LibASym2PosAll.sym2_pos_all7
#print axioms LibASym2PosAll.sym2_pos_all163
