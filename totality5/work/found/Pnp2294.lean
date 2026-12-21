/-
  T330 piece 2294. found/Pnp2294 -- the diagonal verifier with a quasi-polynomial certificate bound (M5 route (b),
  step 2: the quasi-polynomial time hierarchy, verifier).

  The verifier vF of Pnp267 with its polynomial certificate bound B replaced by the capped quasi-polynomial bound
  bqX u x = qcap c a |u| |x| (Pnp2293), capped at the length of the verifier input x = enc z w. The clocks become
  clk u x = A(|u| + |u| + 2 + bqX u x), which cover a verifier of time A on enc u w whenever |w| <= bqX u x. All the
  pieces stay computed (CompF) on every string, because the capped bound is at most (a + 1)(|x| + 1). The two cases on
  standard inputs and the chain are in the next pieces.
    * bqX, KXq, clk, tXq, t0Xq, accXq, simXq, z0Fq, DnXq, bfXq, endXq, vFq;
    * le3, cf_bq, cf_clk, cf_KXq, cf_accXq, cf_simXq, cf_z0Fq, cf_DnXq, cf_bfXq, cf_endXq, cf_vFq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2293
import found.Pnp267

namespace Found.Pnp2294

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf219 (CompF IsE sE sE_enc cf_comp cf_ext)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2)
open Found.Owf283 (cf_selS)
open Found.Pnp241 (selE)
open Found.Pnp253 (trk)
open Found.Pnp263 (UR2 accF cf_accF)
open Found.Pnp264 (dK iter_val cf_pwI pwB cf_pwB)
open Found.Pnp265 (t3 bfV cf_bf)
open Found.Pnp266 (wR cf_wR)
open Found.Pnp267 (T cX nX yX z0X cf_cX cf_nX cf_yX cf_z0X cf_len' cf_add bound_of_cf hBn_ex)
open Found.Pnp2292 (cf_powN)
open Found.Pnp2293 (qcap cf_qcap)

section
variable (A : PE) (c a : Nat)

/-- The certificate bound of u, capped at the length of the verifier input x. -/
def bqX (u x : List Bool) : Nat := qcap c a u.length x.length
def KXq (x : List Bool) : Nat := bqX c a (z0X x) x + 1
/-- The clock for a verifier of time A on enc u w with |w| <= bqX u x. -/
def clk (u x : List Bool) : Nat := pe A (u.length + u.length + 2 + bqX c a u x)
def tXq (x : List Bool) : Nat := clk A c a (yX x) x
def t0Xq (x : List Bool) : Nat := clk A c a (z0X x) x
def accXq (x : List Bool) : List Bool := accF (enc (tr (tXq A c a x)) (enc (cX x) (enc (yX x) (wR x))))
def simXq (x : List Bool) : List Bool := selE (accXq A c a x) [] (wR x).length (bqX c a (yX x) x)
def z0Fq (x : List Bool) : List Bool := t3 (tr (t0Xq A c a x)) (cX x) (z0X x)
def DnXq (x : List Bool) : Nat := dK (nX x + 1) (KXq c a x)
def bfXq (x : List Bool) : List Bool := bfV (z0Fq A c a x) (KXq c a x) (DnXq c a x)
def endXq (x : List Bool) : List Bool := selE [] (tr 1) 1 (bfXq A c a x).length

/-- The diagonal verifier with the capped quasi-polynomial certificate bound. -/
def vFq (x : List Bool) : List Bool := selE (simXq A c a x) (endXq A c a x) 1 (pwB (nX x) (KXq c a x)).length

theorem le3 (n : Nat) : (n + 1) + (n + 1) + 2 + (n + 1) <= pe (.add (.mul (.c 3) .x) (.c 5)) n := by
  show (n + 1) + (n + 1) + 2 + (n + 1) <= 3 * n + 5
  exact Nat.le_of_eq (by lib_nat)

theorem cf_bq (h : List Bool -> List Bool) (ch : CompF T h) : CompF T (fun x => tr (bqX c a (h x) x)) :=
  cf_qcap T (fun x => (h x).length) (fun x => x.length) (cf_len' h ch) (cf_len T) c a _ (fun x _ => le3 x.length)

theorem cf_clk (h : List Bool -> List Bool) (ch : CompF T h) : CompF T (fun x => tr (clk A c a (h x) x)) := by
  have cL := cf_len' h ch
  have cN := cf_add T _ _ (cf_add T _ (fun _ => 2) (cf_add T _ _ cL cL) (trk T 2)) (cf_bq c a h ch)
  exact cf_powN T _ cN A

theorem cf_KXq : CompF T (fun x => tr (KXq c a x)) :=
  cf_add T _ (fun _ => 1) (cf_bq c a z0X cf_z0X) (cf_one T)

theorem cf_accXq : CompF T (accXq A c a) := by
  have cW : CompF T (fun x => enc (tr (tXq A c a x)) (enc (cX x) (enc (yX x) (wR x)))) :=
    cf_cons2 T _ _ (cf_clk A c a yX cf_yX) (cf_cons2 T _ _ cf_cX (cf_cons2 T _ _ cf_yX cf_wR))
  exact cf_comp T UR2 _ accF cW cf_accF (fun x _ =>
    Exists.intro (tXq A c a x) (Exists.intro (cX x) (Exists.intro (enc (yX x) (wR x)) rfl)))

theorem cf_simXq : CompF T (simXq A c a) :=
  cf_selS T (accXq A c a) (fun _ => []) (fun x => (wR x).length) (fun x => bqX c a (yX x) x)
    (cf_accXq A c a) (cf_nil T) (cf_len' wR cf_wR) (cf_bq c a yX cf_yX)

theorem cf_z0Fq : CompF T (z0Fq A c a) :=
  cf_cons2 T _ _ (cf_clk A c a z0X cf_z0X) (cf_cons2 T _ _ cf_cX (cf_cons2 T _ _ cf_z0X (cf_nil T)))

theorem cf_DnXq : CompF T (fun x => tr (DnXq c a x)) := by
  have ⟨Bn, hBn⟩ := hBn_ex
  have cI := cf_pwI T nX (KXq c a) cf_nX (cf_KXq c a) Bn hBn
  exact cf_ext T _ _ (cf_comp T IsE _ sE cI Found.Owf219.cf_drop (fun x _ => by
      rw [iter_val]; exact Exists.intro _ (Exists.intro _ rfl)))
    (fun x _ => by rw [iter_val, sE_enc]; rfl)

theorem cf_bfXq : CompF T (bfXq A c a) := by
  have cL := cf_len' (z0Fq A c a) (cf_z0Fq A c a)
  have cK := cf_KXq c a
  have cD := cf_DnXq c a
  have cDD := cf_add T _ (fun _ => 2) (cf_add T _ _ cD cD) (trk T 2)
  have cKK := cf_add T _ (fun _ => 2) (cf_add T _ _ cK cK) (trk T 2)
  have cR := cf_add T _ _ cKK (cf_add T (fun _ => 1 + 1 + 2) _ (trk T (1 + 1 + 2))
    (cf_add T _ _ cDD (cf_add T _ (fun _ => 0) cDD (trk T 0))))
  have cAll := cf_add T _ _ (cf_add T _ (fun _ => 2) (cf_add T _ _ cL cL) (trk T 2)) cR
  have ⟨Bd, hBd⟩ := bound_of_cf T _ cAll
  exact cf_bf T (z0Fq A c a) (KXq c a) (DnXq c a)
    (fun x _ => Exists.intro (t0Xq A c a x) (Exists.intro (cX x) (Exists.intro (z0X x) rfl)))
    (cf_z0Fq A c a) cK cD Bd hBd

theorem cf_endXq : CompF T (endXq A c a) :=
  cf_selS T (fun _ => []) (fun _ => tr 1) (fun _ => 1) (fun x => (bfXq A c a x).length)
    (cf_nil T) (cf_one T) (cf_one T) (cf_len' (bfXq A c a) (cf_bfXq A c a))

theorem cf_vFq : CompF T (vFq A c a) := by
  have ⟨Bn, hBn⟩ := hBn_ex
  have cP := cf_pwB T nX (KXq c a) cf_nX (cf_KXq c a) Bn hBn
  exact cf_selS T (simXq A c a) (endXq A c a) (fun _ => 1) (fun x => (pwB (nX x) (KXq c a x)).length)
    (cf_simXq A c a) (cf_endXq A c a) (cf_one T) (cf_len' _ cP)

end

end Found.Pnp2294
#print axioms Found.Pnp2294.bqX
#print axioms Found.Pnp2294.KXq
#print axioms Found.Pnp2294.clk
#print axioms Found.Pnp2294.tXq
#print axioms Found.Pnp2294.t0Xq
#print axioms Found.Pnp2294.accXq
#print axioms Found.Pnp2294.simXq
#print axioms Found.Pnp2294.z0Fq
#print axioms Found.Pnp2294.DnXq
#print axioms Found.Pnp2294.bfXq
#print axioms Found.Pnp2294.endXq
#print axioms Found.Pnp2294.vFq
#print axioms Found.Pnp2294.le3
#print axioms Found.Pnp2294.cf_bq
#print axioms Found.Pnp2294.cf_clk
#print axioms Found.Pnp2294.cf_KXq
#print axioms Found.Pnp2294.cf_accXq
#print axioms Found.Pnp2294.cf_simXq
#print axioms Found.Pnp2294.cf_z0Fq
#print axioms Found.Pnp2294.cf_DnXq
#print axioms Found.Pnp2294.cf_bfXq
#print axioms Found.Pnp2294.cf_endXq
#print axioms Found.Pnp2294.cf_vFq
