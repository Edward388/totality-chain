/-
  ym/CellMove — T45, CL1-b3 (Band0, region of BandP, step 47m-15eg): **the exchange for the function of the cell**.
  ym/WtAve asks for ∫ g(t⁻¹ y) f(y) dy = ∫ g(y) f(t y) dy.  For the function g of the cell and a polynomial f of the links this is the invariance of the mean, exact at every order.
    gf_pn    the function of the cell with the power k is a polynomial of degree k in every link
    mv       **the exchange**
    wt       the exchange for the weight of the box
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellSum
import ym.WtAve

namespace CellMove

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open CubeMono (I I_cg)
open PolyInv (Ri Li)
open SliceGp (Un Cf unG cfG un_ext)
open LinkInv (Pd PN wn ln conf)
open PolyMap
open BmpMean (gf g1 pd_p)
open BoxShift TreeAll
open AxOne (Sg)
open GridCfg (de fw fw_pn)

theorem g1_pd (k : Nat) (b : Un ratR) : Pd k (g1 k b) := by
  have h := pd_cmp k 1 _ (fun u => (unG ratR).mu ((unG ratR).iv b) u) (pm_mu 0 1 _ _ (pm_c 0 ((unG ratR).iv b)) pm_id) (pd_p k)
  exact pd_le _ k (Nat.le_of_eq (Nat.mul_one k)) _ h

/-- **the degree** -/
theorem gf_pn (k : Nat) : ∀ (n : Nat) (b : Cf ratR n), PN k n (gf k n b)
  | 0, _ => trivial
  | n + 1, b => ⟨fun y => pd_cg k _ _ (fun u => ratR.mul_comm _ _) (pd_sc k (gf k n b.2 y) _ (g1_pd k b.1)),
      fun x => pn_le (0 + k) k (Nat.le_of_eq (Nat.zero_add k)) n _ (pn_mu 0 k n _ _ (pn_c 0 (g1 k b.1 x) n) (gf_pn k n b.2))⟩

theorem ivv : ∀ (n : Nat) (x : Cf ratR n), (cfG ratR n).iv ((cfG ratR n).iv x) = x
  | 0, _ => rfl
  | n + 1, x => Prod.ext (un_ext ratR _ _ (by
      show TwistGap.qc ratR (TwistGap.qc ratR x.1.1) = x.1.1
      generalize x.1.1 = a
      cases a with | mk a v =>
      cases v
      apply SheetSum.h4_ext <;> (dsimp only [TwistGap.qc, TwistGap.ng]; try lib_ring))) (ivv n x.2)

theorem lc (n : Nat) (t y : Cf ratR n) : (cfG ratR n).mu ((cfG ratR n).iv t) ((cfG ratR n).mu t y) = y := by
  have h := (cfG ratR n).can ((cfG ratR n).iv t) y
  rw [ivv] at h
  exact h

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

include hq in
/-- **the exchange** -/
theorem mv (k E n : Nat) (hD : k + E ≤ D) (b t : Cf ratR n) (F : Cf ratR n → Q) (hF : PN E n F) :
    I ratR (wn w n) (ln l n) (fun y => ratR.mul (gf k n b ((cfG ratR n).mu ((cfG ratR n).iv t) y)) (F y)) = I ratR (wn w n) (ln l n) (fun y => ratR.mul (gf k n b y) (F ((cfG ratR n).mu t y))) := by
  have p := pn_cmp k (0 + 1) n (gf k n b) (fun y => (cfG ratR n).mu ((cfG ratR n).iv t) y) (cm_mu 0 1 n _ _ (cm_c 0 n ((cfG ratR n).iv t)) (cm_id n)) (gf_pn k n b)
  have r := pn_mu (k * (0 + 1)) E n _ _ p hF
  have e : k * (0 + 1) + E ≤ D := by
    rw [Nat.zero_add, Nat.mul_one]
    exact hD
  refine ((conf w l D hq n _ (pn_le _ D e _ _ r)).2 t).symm.trans (I_cg ratR _ _ _ _ (fun y => ?_))
  show ratR.mul (gf k n b ((cfG ratR n).mu ((cfG ratR n).iv t) ((cfG ratR n).mu t y))) _ = _
  rw [lc]

include hq in
/-- **the weight of the box** -/
theorem wt {i j : Nat} {T : Trs i j} (S : Sg T) (N : Nat) (lm K' : Q) (k : Nat) (hD : k + de 4 (N + 1) ≤ D) (b t : Cf ratR S.b) :
    I ratR (wn w S.b) (ln l S.b) (fun y => ratR.mul (gf k S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv t) y)) (fw S N lm K' y)) = I ratR (wn w S.b) (ln l S.b) (fun y => ratR.mul (gf k S.b b y) (fw S N lm K' ((cfG ratR S.b).mu t y))) :=
  mv w l D hq k _ S.b hD b t _ (fw_pn S N lm K')
end

end CellMove
#print axioms CellMove.g1_pd
#print axioms CellMove.gf_pn
#print axioms CellMove.ivv
#print axioms CellMove.lc
#print axioms CellMove.mv
#print axioms CellMove.wt
