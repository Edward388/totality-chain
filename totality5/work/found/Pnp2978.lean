/-
  T330 piece 2978. found/Pnp2978 -- cell 3, step C3-7 (s3, TL4d): the interpreter theorem with size bounds only.
  vl_compS replaces the hypothesis on the lengths of all machine states in vl_compE (Pnp2974) by bounds on the
  instrumented semantics: if the step count d and the size m of the evaluation are at most pe Q |z|, and the
  expression and the bodies have codes of length at most a constant EM, then every state code is at most pe (bB Q EM)
  |z| (state_bound, from seg_top, cS_len and run_cnt).
    * mul_le2, bF, bC, bB, state_bound, vl_compS.
  CIC dependence: none.
-/
import found.Pnp2977
import found.Pnp2974
namespace Found.Pnp2978
set_option autoImplicit false
open Found.Pnp2963
open Found.Pnp2964
open Found.Pnp2965
open Found.Pnp2975 (evm)
open Found.Pnp2976
open Found.Pnp2977
open Found.Owf219 (CompF)
open Found.Pnp3 (PE pe)

theorem mul_le2 {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.mul_le_mul h1 h2

def bF (Q : PE) : PE := .add (.c 1) (.mul (.c 2) Q)
def bC (Q : PE) (EM : Nat) : PE :=
  .add (.add (.add (.add (.c (4 * EM)) Q) (.c 14)) (.add (.add (.c (4 * EM)) Q) (.c 14))) (.c 2)
def bB (Q : PE) (EM : Nat) : PE :=
  .add (.add (.add (.add (.mul (bF Q) (bC Q EM)) (.c 2)) (.add (.mul (bF Q) (bC Q EM)) (.c 2))) (.c 2))
    (.add (.mul Q (.add (.add Q Q) (.c 2))) (.c 2))

/-- **every state of the run has a code of length at most pe (bB Q EM) n.** -/
theorem state_bound (P : List E) (EM : Nat) (hB : BodOK P EM) (e : E) (he : (cE e).length <= EM) (x : V) (w : V)
    (k d m : Nat) (Q : PE) (nz : Nat) (h : evm P k x e = some (w, d, m)) (hd : d <= pe Q nz) (hm : m <= pe Q nz) :
    forall i, i <= d -> (cS (run P i ([.ev e x], []))).length <= pe (bB Q EM) nz := by
  intro i hi
  have hg := seg_top P (pe Q nz) EM k x e w d m hB h he hm i hi
  have hl := cS_len (pe Q nz) EM (run P i ([.ev e x], [])) hg.1 hg.2
  have hc := run_cnt P i ([.ev e x], [])
  have hiD : i <= pe Q nz := Nat.le_trans hi hd
  have hF : (run P i ([.ev e x], [])).1.length <= pe (bF Q) nz :=
    Nat.le_trans hc.1 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hiD) 1)
  have hV : (run P i ([.ev e x], [])).2.length <= pe Q nz := by
    have h2 := hc.2
    rw [show ([] : List V).length + i = i from Nat.zero_add i] at h2
    exact Nat.le_trans h2 hiD
  have hFC := mul_le2 hF (Nat.le_refl (KB (pe Q nz) EM + KB (pe Q nz) EM + 2))
  refine Nat.le_trans hl ?_
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hFC 2) (Nat.add_le_add_right hFC 2)) 2)
    (Nat.add_le_add_right (mul_le2 hV (Nat.le_refl _)) 2)

/-- **The interpreter theorem with bounds on the step count and the size only.** -/
theorem vl_compS (P : List E) (e : E) (R : List Bool -> Prop) (X : List Bool -> List Bool) (xin wout : List Bool -> V)
    (dz : List Bool -> Nat) (Q : PE) (EM : Nat) (hB : BodOK P EM) (he : (cE e).length <= EM) (cX : CompF R X)
    (hX : forall z, R z -> X z = cV (xin z))
    (hev : forall z, R z -> Exists fun k : Nat => Exists fun m : Nat =>
      evm P k (xin z) e = some (wout z, dz z, m) /\ m <= pe Q z.length)
    (hd : forall z, R z -> dz z <= pe Q z.length) :
    CompF R (fun z => cV (wout z)) := by
  refine Found.Pnp2974.vl_compE P e R X xin wout dz Q (bB Q EM) cX hX ?_ hd ?_
  · intro z hz
    have ⟨k, m, h, _⟩ := hev z hz
    exact ⟨k, Found.Pnp2975.evm_ev P k (xin z) e (wout z) (dz z) m h⟩
  · intro z hz
    have ⟨k, m, h, hm⟩ := hev z hz
    exact state_bound P EM hB e he (xin z) (wout z) k (dz z) m Q z.length h (hd z hz) hm

end Found.Pnp2978

#print axioms Found.Pnp2978.mul_le2
#print axioms Found.Pnp2978.state_bound
#print axioms Found.Pnp2978.vl_compS
