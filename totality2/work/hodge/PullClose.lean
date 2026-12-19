/-
  hodge/PullClose.lean — HODGE goal HC-T3c-3f (the pulled-back term at two close parameter points): if at
  approximation index n every coordinate of every derivative of sigma at t and t' is bounded by B (componentwise)
  and they differ by at most delta, and the term's coefficients c (at t) and c' (at t') satisfy |c - c'| <= Cd and
  |c'| <= Cb, then with d = sigma.d = |I| + |J|
      |pullTerm sigma tau t n - pullTerm sigma tau t' n| <= 2 (Cd pB B d + Cb delta dB B 1 d)   (componentwise).
  From hodge/PullEv.pull_ev, hodge/GDet.det_bd, hodge/GDetLin.det_lin and GDet.gbd_sub_mul.
    ok_eT        the entry conditions for both kinds of symbols (conjugated or not)
    pull_close   the statement
  Lean 4 core plus hodge/PullEv, hodge/GDetLin. Proofs by hand.
-/
import hodge.PullEv
import hodge.GDetLin

namespace PullClose
open Open.HodgeF LibRat Open.RQ LibRing BdLip GBd GDet GDetLin PullEv

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The entry conditions hold for every symbol.** -/
theorem ok_eT (σ : SSimplex) (t t' : List Q) (n : Nat) (B δ : Q)
    (h : ∀ j b, Ok B δ (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n)) :
    ∀ x : Bool × Nat × Nat, Ok B δ (eT σ t n x) (eT σ t' n x)
  | (false, j, b) => h j b
  | (true, j, b) =>
    ⟨gbd_conj _ _ (h j b).1, gbd_conj _ _ (h j b).2.1, by
      show GBd (gsub (gconj (nthD (σ.der b t) j zeroC n)) (gconj (nthD (σ.der b t') j zeroC n))) δ
      rw [conj_sub]
      exact gbd_conj _ _ (h j b).2.2⟩

/-- **The pulled-back term moves by at most 2 (Cd pB + Cb delta dB) between close parameter points.** -/
theorem pull_close (σ : SSimplex) (τ : FTerm) (t t' : List Q) (n : Nat) (B δ Cd Cb : Q) (hB : ratPos.nn B)
    (hδ : ratPos.nn δ) (hd : τ.I.length + τ.J.length = σ.d)
    (h : ∀ j b, Ok B δ (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n))
    (hcc : GBd (gsub (τ.coef ((σ.map t).map (fun c => c n))) (τ.coef ((σ.map t').map (fun c => c n)))) Cd)
    (hc' : GBd (τ.coef ((σ.map t').map (fun c => c n))) Cb) :
    GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n))
      (A (A (M Cd (pB B σ.d)) (M Cd (pB B σ.d))) (A (M Cb (M δ (dB B ratR.one σ.d))) (M Cb (M δ (dB B ratR.one σ.d))))) := by
  have hl : (symRows σ τ).length = σ.d := (len_rows σ τ).trans hd
  have hok : ∀ r, r ∈ symRows σ τ → ∀ x, x ∈ r → Ok B δ (eT σ t n x) (eT σ t' n x) :=
    fun _ _ x _ => ok_eT σ t t' n B δ h x
  have db := det_bd (eT σ t n) (eT σ t' n) B δ hB hδ σ.d (symRows σ τ) hl hok
  have dl := det_lin (eT σ t n) (eT σ t' n) B δ hB hδ σ.d (symRows σ τ) hl hok
  rw [pull_ev σ τ t n, pull_ev σ τ t' n]
  exact gbd_sub_mul _ _ _ _ _ _ _ _ hcc db.1 hc' dl

end PullClose

#print axioms PullClose.ok_eT
#print axioms PullClose.pull_close
