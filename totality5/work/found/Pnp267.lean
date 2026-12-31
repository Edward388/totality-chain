/-
  T330 piece 267. found/Pnp267 -- the verifier of the diagonal language (route V2d, part 2:
  material for the nondeterministic time hierarchy).

  Fix polynomials A (time) and B (certificate length). On x = enc z w the verifier reads z as
  (c, n) (Pnp266), sets y' = zc c (n + 1), z0 = zc c 0, K = pe B |z0| + 1 and the clocks
  t = pe A' |y'|, t0 = pe A' |z0| with A' = A o (2x + 2 + B). When n < 2^K (Pnp264) it accepts
  when |w| <= pe B |y'| and the code c accepts enc y' w within t steps (Pnp263); otherwise it
  ignores w and accepts when the exhaustive search (Pnp265) over the certificates of z0 finds
  none. The verifier is computed on every string; its two cases are given on standard inputs.
  The trajectory bounds come from a general bound on computed outputs (Owf125.frun_len).
    * bound_of_cf, cf_add: the length bound of a computed unary output;
    * A', cX, nX, yX, z0X, KX, tX, t0X, accX, simX, z0F, DnX, bfX, endX, vF;
    * cf_vF, vF_sim, vF_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp266

namespace Found.Pnp267

open Found.Pnp3 (PE pe comp)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE sE sE_enc cf_comp cf_ext cf_mono)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf283 (cf_selS)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp253 (trk)
open Found.Pnp258 (cE cf_cE tr_add cf_trpe)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp263 (UR2 accF cf_accF wU)
open Found.Pnp264 (dK dK_a dbS iter_val cf_pwI pwB cf_pwB pw_small pw_big)
open Found.Pnp265 (t3 bfV cf_bf)
open Found.Pnp266 (zc nE cE_zc nE_zc cf_nE cf_zc wR wR_enc cf_wR)

/-- A computed unary output has polynomially bounded length. -/
theorem bound_of_cf (P : List Bool -> Prop) (g : List Bool -> Nat) (c : CompF P (fun z => tr (g z))) :
    Exists fun Bd : PE => forall z, P z -> g z <= pe Bd z.length :=
  match c with
  | Exists.intro Fs (Exists.intro cf hF) =>
    Exists.intro (.add cf .x) (fun z hz => by
      have l := Found.Owf125.frun_len Fs _ z _ (hF z (tr (g z)) (And.intro hz rfl))
      rw [tr_len] at l
      exact l)

theorem cf_add (P : List Bool -> Prop) (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z)))
    (cb : CompF P (fun z => tr (b z))) : CompF P (fun z => tr (a z + b z)) :=
  cf_ext P _ _ (cf_app2 P _ _ ca cb) (fun z _ => (tr_add (a z) (b z)).symm)

section
variable (A B : PE)

def A' : PE := comp A (.add (.add (.mul (.c 2) .x) (.c 2)) B)

def cX (x : List Bool) : List Bool := cE (fET x)
def nX (x : List Bool) : Nat := nE (fET x)
def yX (x : List Bool) : List Bool := zc (cX x) (nX x + 1)
def z0X (x : List Bool) : List Bool := zc (cX x) 0
def KX (x : List Bool) : Nat := pe B (z0X x).length + 1
def tX (x : List Bool) : Nat := pe (A' A B) (yX x).length
def t0X (x : List Bool) : Nat := pe (A' A B) (z0X x).length
def accX (x : List Bool) : List Bool := accF (enc (tr (tX A B x)) (enc (cX x) (enc (yX x) (wR x))))
def simX (x : List Bool) : List Bool := selE (accX A B x) [] (wR x).length (pe B (yX x).length)
def z0F (x : List Bool) : List Bool := t3 (tr (t0X A B x)) (cX x) (z0X x)
def DnX (x : List Bool) : Nat := dK (nX x + 1) (KX B x)
def bfX (x : List Bool) : List Bool := bfV (z0F A B x) (KX B x) (DnX B x)
def endX (x : List Bool) : List Bool := selE [] (tr 1) 1 (bfX A B x).length

/-- The verifier of the diagonal language. -/
def vF (x : List Bool) : List Bool := selE (simX A B x) (endX A B x) 1 (pwB (nX x) (KX B x)).length

abbrev T : List Bool -> Prop := fun _ => True

theorem cf_cX : CompF T cX := cf_comp T T fET cE cf_fET cf_cE (fun _ _ => True.intro)
theorem cf_nX : CompF T (fun x => tr (nX x)) :=
  cf_comp T T fET (fun y => tr (nE y)) cf_fET cf_nE (fun _ _ => True.intro)
theorem cf_yX : CompF T yX :=
  cf_zc T cX (fun x => nX x + 1) cf_cX (cf_add T nX (fun _ => 1) cf_nX (cf_one T))
theorem cf_z0X : CompF T z0X := cf_zc T cX (fun _ => 0) cf_cX (cf_nil T)

theorem cf_lenpe (C : PE) (h : List Bool -> List Bool) (c : CompF T h) :
    CompF T (fun x => tr (pe C (h x).length)) :=
  cf_comp T T h (fun u => tr (pe C u.length)) c (cf_trpe T C) (fun _ _ => True.intro)

theorem cf_KX : CompF T (fun x => tr (KX B x)) :=
  cf_add T (fun x => pe B (z0X x).length) (fun _ => 1) (cf_lenpe B z0X cf_z0X) (cf_one T)

theorem cf_len' (h : List Bool -> List Bool) (c : CompF T h) : CompF T (fun x => tr (h x).length) :=
  cf_comp T T h (fun y => tr y.length) c (cf_len _) (fun _ _ => True.intro)

theorem cf_accX : CompF T (accX A B) := by
  have cW : CompF T (fun x => enc (tr (tX A B x)) (enc (cX x) (enc (yX x) (wR x)))) :=
    cf_cons2 T _ _ (cf_lenpe (A' A B) yX cf_yX) (cf_cons2 T _ _ cf_cX (cf_cons2 T _ _ cf_yX cf_wR))
  exact cf_comp T UR2 _ accF cW cf_accF (fun x _ =>
    Exists.intro (tX A B x) (Exists.intro (cX x) (Exists.intro (enc (yX x) (wR x)) rfl)))

theorem cf_simX : CompF T (simX A B) :=
  cf_selS T (accX A B) (fun _ => []) (fun x => (wR x).length) (fun x => pe B (yX x).length)
    (cf_accX A B) (cf_nil T) (cf_len' wR cf_wR) (cf_lenpe B yX cf_yX)

theorem cf_z0F : CompF T (z0F A B) :=
  cf_cons2 T _ _ (cf_lenpe (A' A B) z0X cf_z0X) (cf_cons2 T _ _ cf_cX (cf_cons2 T _ _ cf_z0X (cf_nil T)))

theorem hBn_ex : Exists fun Bn : PE => forall z, T z ->
    (nX z + 1) + (nX z + 1) + 2 + (nX z + 1) <= pe Bn z.length := by
  have c1 : CompF T (fun x => tr (nX x + 1)) := cf_add T nX (fun _ => 1) cf_nX (cf_one T)
  exact bound_of_cf T _ (cf_add T _ (fun x => nX x + 1) (cf_add T _ (fun _ => 2) (cf_add T _ _ c1 c1) (trk T 2)) c1)

theorem cf_DnX : CompF T (fun x => tr (DnX B x)) := by
  have ⟨Bn, hBn⟩ := hBn_ex
  have cI := cf_pwI T nX (KX B) cf_nX (cf_KX B) Bn hBn
  exact cf_ext T _ _ (cf_comp T IsE _ sE cI Found.Owf219.cf_drop (fun x _ => by
      rw [iter_val]; exact Exists.intro _ (Exists.intro _ rfl)))
    (fun x _ => by rw [iter_val, sE_enc]; rfl)

theorem cf_bfX : CompF T (bfX A B) := by
  have cL := cf_len' (z0F A B) (cf_z0F A B)
  have cK := cf_KX B
  have cD := cf_DnX B
  have cDD := cf_add T _ (fun _ => 2) (cf_add T _ _ cD cD) (trk T 2)
  have cKK := cf_add T _ (fun _ => 2) (cf_add T _ _ cK cK) (trk T 2)
  have cR := cf_add T _ _ cKK (cf_add T (fun _ => 1 + 1 + 2) _ (trk T (1 + 1 + 2))
    (cf_add T _ _ cDD (cf_add T _ (fun _ => 0) cDD (trk T 0))))
  have cAll := cf_add T _ _ (cf_add T _ (fun _ => 2) (cf_add T _ _ cL cL) (trk T 2)) cR
  have ⟨Bd, hBd⟩ := bound_of_cf T _ cAll
  exact cf_bf T (z0F A B) (KX B) (DnX B)
    (fun x _ => Exists.intro (t0X A B x) (Exists.intro (cX x) (Exists.intro (z0X x) rfl)))
    (cf_z0F A B) cK cD Bd hBd

theorem cf_endX : CompF T (endX A B) :=
  cf_selS T (fun _ => []) (fun _ => tr 1) (fun _ => 1) (fun x => (bfX A B x).length)
    (cf_nil T) (cf_one T) (cf_one T) (cf_len' (bfX A B) (cf_bfX A B))

theorem cf_vF : CompF T (vF A B) := by
  have ⟨Bn, hBn⟩ := hBn_ex
  have cP := cf_pwB T nX (KX B) cf_nX (cf_KX B) Bn hBn
  exact cf_selS T (simX A B) (endX A B) (fun _ => 1) (fun x => (pwB (nX x) (KX B x)).length)
    (cf_simX A B) (cf_endX A B) (cf_one T) (cf_len' _ cP)

/-! ## The two cases on standard inputs -/

section
variable (c : List Bool) (n : Nat) (w : List Bool)

theorem cX_val : cX (enc (zc c n) w) = c := by
  show cE (fET (enc (zc c n) w)) = c
  rw [fET_enc, cE_zc]

theorem nX_val : nX (enc (zc c n) w) = n := by
  show nE (fET (enc (zc c n) w)) = n
  rw [fET_enc, nE_zc]

/-- The certificate bound K of the code c. -/
def Kc : Nat := pe B (zc c 0).length + 1

theorem KX_val : KX B (enc (zc c n) w) = Kc B c := by
  show pe B (zc (cX (enc (zc c n) w)) 0).length + 1 = _
  rw [cX_val]
  rfl

theorem vF_sim (h : n < pow2 (Kc B c)) :
    vF A B (enc (zc c n) w) =
      selE (accF (wU (pe (A' A B) (zc c (n + 1)).length) c (enc (zc c (n + 1)) w))) [] w.length
        (pe B (zc c (n + 1)).length) := by
  have hp : pwB (nX (enc (zc c n) w)) (KX B (enc (zc c n) w)) = tr 1 := by
    rw [nX_val, KX_val]
    exact pw_small n (Kc B c) h
  unfold vF
  rw [hp]
  rw [sel_le _ _ 1 (tr 1).length (Nat.le_refl 1)]
  unfold simX accX tX yX
  rw [cX_val, nX_val, wR_enc]
  rfl

theorem vF_end (h : pow2 (Kc B c) <= n) :
    vF A B (enc (zc c n) w) =
      selE [] (tr 1) 1 (bfV (t3 (tr (pe (A' A B) (zc c 0).length)) c (zc c 0)) (Kc B c) (pow2 (Kc B c))).length := by
  have hp : pwB (nX (enc (zc c n) w)) (KX B (enc (zc c n) w)) = [] := by
    rw [nX_val, KX_val]
    exact pw_big n (Kc B c) h
  unfold vF
  rw [hp]
  rw [sel_gt _ _ 1 ([] : List Bool).length (Nat.lt_succ_self 0)]
  have hD : DnX B (enc (zc c n) w) = pow2 (Kc B c) := by
    show dK (nX (enc (zc c n) w) + 1) (KX B (enc (zc c n) w)) = _
    rw [nX_val, KX_val]
    exact dK_a (n + 1) (Kc B c) (Nat.le_trans h (Nat.le_succ n))
  unfold endX bfX
  rw [hD, KX_val]
  unfold z0F t0X z0X
  rw [cX_val]

end

end

end Found.Pnp267

#print axioms Found.Pnp267.bound_of_cf
#print axioms Found.Pnp267.cf_add
#print axioms Found.Pnp267.cf_accX
#print axioms Found.Pnp267.cf_simX
#print axioms Found.Pnp267.cf_DnX
#print axioms Found.Pnp267.cf_bfX
#print axioms Found.Pnp267.cf_endX
#print axioms Found.Pnp267.cf_vF
#print axioms Found.Pnp267.cX_val
#print axioms Found.Pnp267.nX_val
#print axioms Found.Pnp267.KX_val
#print axioms Found.Pnp267.vF_sim
#print axioms Found.Pnp267.vF_end
#print axioms Found.Pnp267.cf_cX
#print axioms Found.Pnp267.cf_nX
#print axioms Found.Pnp267.cf_yX
#print axioms Found.Pnp267.cf_z0X
#print axioms Found.Pnp267.cf_lenpe
#print axioms Found.Pnp267.cf_KX
#print axioms Found.Pnp267.cf_len'
#print axioms Found.Pnp267.cf_z0F
#print axioms Found.Pnp267.hBn_ex
