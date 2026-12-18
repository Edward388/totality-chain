/-
  lang/QuotTop — the quotient of a monic polynomial by a monic polynomial is monic of the difference degree, over
  any commutative ring (LGL P2d-0, T4, K7c, MG9d-3c-3h: the monic cofactor of a level factor has the right length
  for the count bound of lang/RootIdxV). For G = g ++ [1] (degree r = g.length):
      s·G vanishing in degrees ≥ k + r forces s to vanish in degrees ≥ k                      (drop_zero)
  (induction on k; k = 0 is lang/MonicUniq.monic_zero). If p = q G + ρ with ρ of length r and p monic of degree
  d + r, then q is monic of degree d (quot_monic: the high coefficients by drop_zero, the top one by
  lang/PolyTop.top_mul). For the division of lang/MonicDiv this is divM_monic, and with lang/MonicCofL.cof_ev the
  cofactor can be taken as the list firstN q d ++ [1] of length d + 1 (cof_monic_ev).
    drop_zero, quot_monic, divM_monic, cof_monic_ev
  Lean 4 core plus lang/MonicCofL, lang/MonicUniq, lang/PolyTop, lang/MonicD; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicCofL
import lang.MonicUniq
import lang.PolyTop
import lang.MonicD
import lib.RingTac

namespace QuotTop

open DetChain LibRing
open LibPoly (ev)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open MonicD (MonicD firstN)

section
variable {R : Type} (K : CRing R)

/-- **s·G vanishing in degrees ≥ k + deg G forces s to vanish in degrees ≥ k.** -/
theorem drop_zero (g : List R) : ∀ (k : Nat) (s : List R),
    (∀ i, k + g.length ≤ i → coef K (mulR K s (g ++ [K.one])) i = K.zero) → ∀ i, k ≤ i → coef K s i = K.zero
  | 0, s, h, i, _ => MonicUniq.monic_zero K g s (fun i hi => h i (by rw [PolyTop.zadd]; exact hi)) i
  | _ + 1, [], _, i, _ => by cases i <;> rfl
  | k + 1, c :: s, h, i, hi => by
    have h' : ∀ i, k + g.length ≤ i → coef K (mulR K s (g ++ [K.one])) i = K.zero := fun i hi' => by
      have hle : k + 1 + g.length ≤ i + 1 := by
        rw [MonicD.succ_add' k g.length]
        exact Nat.succ_le_succ hi'
      have hlt : g.length < i + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left g.length k) hi')
      have e := h (i + 1) hle
      rw [show mulR K (c :: s) (g ++ [K.one]) = addR K (scal K c (g ++ [K.one])) (K.zero :: mulR K s (g ++ [K.one]))
        from rfl, coef_add, coef_scal, NormCoprime.coef_app_gt K K.one g (i + 1) hlt] at e
      calc coef K (mulR K s (g ++ [K.one])) i
          = K.add (K.mul c K.zero) (coef K (K.zero :: mulR K s (g ++ [K.one])) (i + 1)) := by
            show _ = K.add (K.mul c K.zero) (coef K (mulR K s (g ++ [K.one])) i)
            lib_ring
        _ = K.zero := e
    cases i with
    | zero => exact nomatch hi
    | succ i => exact drop_zero g k s h' i (Nat.le_of_succ_le_succ hi)

/-- **the quotient of a monic p of degree d + r by the monic G of degree r is monic of degree d.** -/
theorem quot_monic (g p q ρ : List R) (d : Nat) (hp : MonicD K p (d + g.length))
    (hd : Ext K p (addR K (mulR K q (g ++ [K.one])) ρ)) (hρ : ρ.length = g.length) : MonicD K q d := by
  have hhi : ∀ i, d + 1 + g.length ≤ i → coef K (mulR K q (g ++ [K.one])) i = K.zero := fun i hi => by
    have hi2 : d + g.length < i := by
      rw [MonicD.succ_add' d g.length] at hi
      exact hi
    have hr : coef K ρ i = K.zero :=
      MonicTest.coef_ge K ρ i (by rw [hρ]; exact Nat.le_trans (Nat.le_add_left g.length d) (Nat.le_of_lt hi2))
    have e := hd i
    rw [coef_add, hr, hp.2 i hi2] at e
    calc coef K (mulR K q (g ++ [K.one])) i = K.add (coef K (mulR K q (g ++ [K.one])) i) K.zero := by lib_ring
      _ = K.zero := e.symm
  have hz : ∀ i, d < i → coef K q i = K.zero := fun i hi => drop_zero K g (d + 1) q hhi i hi
  have hq : PolyTop.TopAt K q d (coef K q d) :=
    ⟨rfl, fun m => hz (m + d + 1) (Nat.lt_succ_of_le (Nat.le_add_left d m))⟩
  have hG : PolyTop.TopAt K (g ++ [K.one]) g.length K.one :=
    ⟨NormCoprime.coef_app_len K K.one g,
      fun m => NormCoprime.coef_app_gt K K.one g (m + g.length + 1) (Nat.lt_succ_of_le (Nat.le_add_left g.length m))⟩
  have ht := PolyTop.top_mul K (g ++ [K.one]) g.length K.one hG q d (coef K q d) hq
  have hr : coef K ρ (d + g.length) = K.zero :=
    MonicTest.coef_ge K ρ (d + g.length) (by rw [hρ]; exact Nat.le_add_left g.length d)
  have e := hd (d + g.length)
  rw [coef_add, ht.1, hr, hp.1] at e
  refine ⟨?_, hz⟩
  calc coef K q d = K.add (K.mul (coef K q d) K.one) K.zero := by lib_ring
    _ = K.one := e.symm

/-- **division of a monic p of degree d + r by g ++ [1] gives a monic quotient of degree d.** -/
theorem divM_monic (g p : List R) (d : Nat) (hp : MonicD K p (d + g.length)) : MonicD K (MonicDiv.divM K g p).1 d :=
  quot_monic K g p _ _ d hp (MonicDiv.divM_ext K g p) (MonicDiv.divM_len K g p)

/-- **h = G1 G2 + M e with h monic of degree d + r: at every point h(x) = B(x) G1(x) + M E, B monic of length d + 1.** -/
theorem cof_monic_ev (M x : R) (g1 G2 e h : List R) (d : Nat) (hm : MonicD K h (d + g1.length))
    (hh : Ext K h (addR K (mulR K (g1 ++ [K.one]) G2) (scal K M e))) :
    Exists fun E : R => ev K h x
      = K.add (K.mul (ev K (firstN K (MonicDiv.divM K g1 h).1 d ++ [K.one]) x) (ev K (g1 ++ [K.one]) x)) (K.mul M E) :=
  match MonicCofL.cof_ev K M x g1 G2 e h hh with
  | ⟨E, hE⟩ => ⟨E, by
      rw [hE, MonicDiv.ev_ext K x _ _ (MonicD.monic_split K d _ (divM_monic K g1 h d hm))]⟩

end

end QuotTop

#print axioms QuotTop.drop_zero
#print axioms QuotTop.quot_monic
#print axioms QuotTop.divM_monic
#print axioms QuotTop.cof_monic_ev
