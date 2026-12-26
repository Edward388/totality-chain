/-
  T330 piece 2946. found/Pnp2946 -- cell 3, step C3-7 (s2c-2): the transducer step gT is polynomial-time computable.
  ET z: z has the seven-field shape mkT t j m k a r o of Pnp2945. On ET the seven projections are CompF (cp0..cp6,
  by fE and sE of Owf219 through the shapes shp0..shp6), and the selections sw7, bsw, msw and the constant code ccE are
  CompF whenever their parts are (cf_sw7, cf_bsw, cf_msw, cf_ccE, from Pnp1010.cf_sel through Pnp2445.cf_selK,
  cf_leadOf, cf_tkK, cf_dpK and Owf275.cf_dp2). So the field maps nTag, nJ, nM, nE and the whole step gT are CompF on
  ET (cf_gT), and gT keeps the shape (gT_ET).
    * ET, shp0..shp6, cd1..cd6, cp0..cp6, cf_sw7, cf_bsw, cf_msw, cf_ccE, cf_cons1, cf_mkT, cf_gT, gT_ET.
  CIC dependence: none.
-/
import found.Pnp2945
import found.Pnp2445
namespace Found.Pnp2946
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_selK cf_leadOf cf_tkK cf_dpK)
open Found.Pnp2945

/-- the seven-field states. -/
def ET (z : List Bool) : Prop :=
  Exists fun t => Exists fun j => Exists fun m => Exists fun kk => Exists fun a => Exists fun r => Exists fun o =>
    z = mkT t j m kk a r o

theorem shp0 (z : List Bool) (h : ET z) : IsE (z) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o []))))))))
  exact ⟨_, _, rfl⟩

theorem shp1 (z : List Bool) (h : ET z) : IsE (sE (z)) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o [])))))))))
  rw [sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp2 (z : List Bool) (h : ET z) : IsE (sE (sE (z))) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o []))))))))))
  rw [sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp3 (z : List Bool) (h : ET z) : IsE (sE (sE (sE (z)))) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o [])))))))))))
  rw [sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp4 (z : List Bool) (h : ET z) : IsE (sE (sE (sE (sE (z))))) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o []))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp5 (z : List Bool) (h : ET z) : IsE (sE (sE (sE (sE (sE (z)))))) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o [])))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp6 (z : List Bool) (h : ET z) : IsE (sE (sE (sE (sE (sE (sE (z))))))) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc kk (enc a (enc r (enc o []))))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem cd1 : CompF ET (fun z => sE z) := cf_mono IsE ET sE cf_drop shp0
theorem cd2 : CompF ET (fun z => sE (sE (z))) := cf_comp ET IsE (fun z => sE (z)) sE cd1 cf_drop shp1
theorem cd3 : CompF ET (fun z => sE (sE (sE (z)))) := cf_comp ET IsE (fun z => sE (sE (z))) sE cd2 cf_drop shp2
theorem cd4 : CompF ET (fun z => sE (sE (sE (sE (z))))) := cf_comp ET IsE (fun z => sE (sE (sE (z)))) sE cd3 cf_drop shp3
theorem cd5 : CompF ET (fun z => sE (sE (sE (sE (sE (z)))))) := cf_comp ET IsE (fun z => sE (sE (sE (sE (z))))) sE cd4 cf_drop shp4
theorem cd6 : CompF ET (fun z => sE (sE (sE (sE (sE (sE (z))))))) := cf_comp ET IsE (fun z => sE (sE (sE (sE (sE (z)))))) sE cd5 cf_drop shp5

theorem cp0 : CompF ET p0 := cf_mono IsE ET fE cf_fst shp0
theorem cp1 : CompF ET p1 := cf_comp ET IsE (fun z => sE (z)) fE cd1 cf_fst shp1
theorem cp2 : CompF ET p2 := cf_comp ET IsE (fun z => sE (sE (z))) fE cd2 cf_fst shp2
theorem cp3 : CompF ET p3 := cf_comp ET IsE (fun z => sE (sE (sE (z)))) fE cd3 cf_fst shp3
theorem cp4 : CompF ET p4 := cf_comp ET IsE (fun z => sE (sE (sE (sE (z))))) fE cd4 cf_fst shp4
theorem cp5 : CompF ET p5 := cf_comp ET IsE (fun z => sE (sE (sE (sE (sE (z)))))) fE cd5 cf_fst shp5
theorem cp6 : CompF ET p6 := cf_comp ET IsE (fun z => sE (sE (sE (sE (sE (sE (z))))))) fE cd6 cf_fst shp6

section
variable {P : List Bool -> Prop}

theorem cf_sw7 (A0 A1 A2 A3 A4 A5 A6 : List Bool -> List Bool) (t : List Bool -> Nat) (c0 : CompF P A0) (c1 : CompF P A1)
    (c2 : CompF P A2) (c3 : CompF P A3) (c4 : CompF P A4) (c5 : CompF P A5) (c6 : CompF P A6)
    (ct : CompF P (fun z => tr (t z))) :
    CompF P (fun z => sw7 (A0 z) (A1 z) (A2 z) (A3 z) (A4 z) (A5 z) (A6 z) (t z)) :=
  cf_ext P _ _ (cf_selK _ _ t 0 c0 (cf_selK _ _ t 1 c1 (cf_selK _ _ t 2 c2 (cf_selK _ _ t 3 c3
    (cf_selK _ _ t 4 c4 (cf_selK _ _ t 5 c5 c6 ct) ct) ct) ct) ct) ct) (fun _ _ => rfl)

theorem cf_bsw (F T r : List Bool -> List Bool) (cF : CompF P F) (cT : CompF P T) (cr : CompF P r) :
    CompF P (fun z => bsw (F z) (T z) (r z)) :=
  cf_ext P _ _ (cf_selK _ _ (fun z => lead (tk 1 (r z))) 0 cF cT (cf_leadOf _ (cf_tkK 1 _ cr))) (fun _ _ => rfl)

theorem cf_msw (A0 A1 A2 : List Bool -> List Bool) (m : List Bool -> Nat) (c0 : CompF P A0) (c1 : CompF P A1)
    (c2 : CompF P A2) (cm : CompF P (fun z => tr (m z))) : CompF P (fun z => msw (A0 z) (A1 z) (A2 z) (m z)) :=
  cf_ext P _ _ (cf_selK _ _ m 0 c0 (cf_selK _ _ m 1 c1 c2 cm) cm) (fun _ _ => rfl)

theorem cf_ccE (a : List Bool -> List Bool) (j : List Bool -> Nat) (ca : CompF P a) (cj : CompF P (fun z => tr (j z))) :
    CompF P (fun z => ccE (a z) (j z)) :=
  cf_ext P _ _ (cf_selK (fun _ => [true, false, true, false]) (fun _ => [true, false, false, false])
    (fun z => lead (tk 1 (dp (j z) (a z)))) 0 (cf_const P _) (cf_const P _)
    (cf_leadOf _ (cf_tkK 1 _ (Found.Owf275.cf_dp2 P _ _ cj ca j (fun _ _ => rfl))))) (fun _ _ => rfl)

theorem cf_cons1 (X : List Bool -> List Bool) (cX : CompF P X) : CompF P (fun z => true :: X z) :=
  cf_ext P _ _ (cf_app2 P _ _ (cf_one P) cX) (fun _ _ => rfl)

theorem cf_mkT (t j m kk a r o : List Bool -> List Bool) (ct : CompF P t) (cj : CompF P j) (cm : CompF P m)
    (ck : CompF P kk) (ca : CompF P a) (cr : CompF P r) (co : CompF P o) :
    CompF P (fun z => mkT (t z) (j z) (m z) (kk z) (a z) (r z) (o z)) :=
  cf_cons2 P _ _ ct (cf_cons2 P _ _ cj (cf_cons2 P _ _ cm (cf_cons2 P _ _ ck (cf_cons2 P _ _ ca (cf_cons2 P _ _ cr
    (cf_cons2 P _ _ co (cf_nil P)))))))

end

theorem cf_gT : CompF ET gT := by
  have L0 : CompF ET (fun z => tr (p0 z).length) := cf_lenOf ET _ cp0
  have L1 : CompF ET (fun z => tr (p1 z).length) := cf_lenOf ET _ cp1
  have L2 : CompF ET (fun z => tr (p2 z).length) := cf_lenOf ET _ cp2
  have L3 : CompF ET (fun z => tr (p3 z).length) := cf_lenOf ET _ cp3
  have L5 : CompF ET (fun z => tr (p5 z).length) := cf_lenOf ET _ cp5
  have K : forall l : List Bool, CompF ET (fun _ => l) := fun l => cf_const ET l
  have cTag : CompF ET (fun z => nTag (p0 z).length (p5 z)) :=
    cf_ext ET _ _ (cf_sw7 _ _ _ _ _ _ _ (fun z => (p0 z).length)
      (cf_bsw _ _ _ (K (tr 1)) (K (tr 2)) cp5) (cf_bsw _ _ _ (K (tr 6)) (K (tr 0)) cp5) (cf_bsw _ _ _ (K (tr 3)) (K (tr 5)) cp5)
      (K (tr 4)) (cf_bsw _ _ _ (K (tr 4)) (K (tr 0)) cp5) (cf_bsw _ _ _ (K (tr 4)) (K (tr 5)) cp5)
      (cf_bsw _ _ _ (K (tr 4)) (K (tr 6)) cp5) L0) (fun _ _ => rfl)
  have cJ : CompF ET (fun z => nJ (p0 z).length (p1 z) (p5 z)) :=
    cf_ext ET _ _ (cf_sw7 _ _ _ _ _ _ _ (fun z => (p0 z).length) (K []) (K []) (K []) (K []) (K []) (K [])
      (cf_bsw _ _ _ (K []) (cf_cons1 _ cp1) cp5) L0) (fun _ _ => rfl)
  have cM : CompF ET (fun z => nM (p0 z).length (p2 z) (p3 z) (p5 z)) :=
    cf_ext ET _ _ (cf_sw7 _ _ _ _ _ _ _ (fun z => (p0 z).length) (K []) (cf_bsw _ _ _ cp3 (K []) cp5) (K []) (K []) (K [])
      (K []) (cf_bsw _ _ _ (K []) (cf_dpK 1 _ cp2) cp5) L0) (fun _ _ => rfl)
  have cC : CompF ET (fun z => ccE (p4 z) (p1 z).length) := cf_ccE _ _ cp4 L1
  have cE : CompF ET (fun z => nE (p0 z).length (p1 z).length (p2 z).length (p3 z).length (p4 z) (p5 z)) :=
    cf_ext ET _ _ (cf_sw7 _ _ _ _ _ _ _ (fun z => (p0 z).length) (K [])
      (cf_bsw _ _ _ (cf_selK _ _ (fun z => (p3 z).length) 0 (K [false, false]) (K []) L3) (K [false, true]) cp5)
      (cf_bsw _ _ _ (K []) (K [true, true]) cp5) (cf_bsw _ _ _ (K [true, false, false]) (K [true, false, true]) cp5)
      (cf_bsw _ _ _ (K [false]) (K [true]) cp5) (cf_bsw _ _ _ (K [false]) (K [true]) cp5)
      (cf_bsw _ _ _ (cf_msw _ _ _ (fun z => (p2 z).length) (K [false]) cC cC L2)
        (cf_msw _ _ _ (fun z => (p2 z).length) (K [true]) (K [false, false]) (K []) L2) cp5) L0) (fun _ _ => rfl)
  have cBody := cf_mkT _ _ _ _ _ _ _ cTag cJ cM cp3 cp4 (cf_dpK 1 _ cp5) (cf_app2 ET _ _ cp6 cE)
  exact cf_ext ET _ gT (cf_selK _ _ (fun z => (p5 z).length) 0 (cf_id ET) cBody L5) (fun _ _ => rfl)

/-- the step keeps the shape. -/
theorem gT_ET (z : List Bool) (h : ET z) : ET (gT z) := by
  have ⟨t, j, m, kk, a, r, o, e⟩ := h
  rw [e]
  cases r with
  | nil => rw [gT_nil]; exact ⟨_, _, _, _, _, _, _, rfl⟩
  | cons b r =>
    unfold gT
    have hp := pj7 t j m kk a (b :: r) o
    rw [hp.2.2.2.2.2.1, Found.Pnp241.sel_gt _ _ (b :: r).length 0 (Nat.zero_lt_succ r.length)]
    exact ⟨_, _, _, _, _, _, _, rfl⟩

end Found.Pnp2946

#print axioms Found.Pnp2946.shp0
#print axioms Found.Pnp2946.shp1
#print axioms Found.Pnp2946.shp2
#print axioms Found.Pnp2946.shp3
#print axioms Found.Pnp2946.shp4
#print axioms Found.Pnp2946.shp5
#print axioms Found.Pnp2946.shp6
#print axioms Found.Pnp2946.cd1
#print axioms Found.Pnp2946.cd2
#print axioms Found.Pnp2946.cd3
#print axioms Found.Pnp2946.cd4
#print axioms Found.Pnp2946.cd5
#print axioms Found.Pnp2946.cd6
#print axioms Found.Pnp2946.cp0
#print axioms Found.Pnp2946.cp1
#print axioms Found.Pnp2946.cp2
#print axioms Found.Pnp2946.cp3
#print axioms Found.Pnp2946.cp4
#print axioms Found.Pnp2946.cp5
#print axioms Found.Pnp2946.cp6
#print axioms Found.Pnp2946.cf_sw7
#print axioms Found.Pnp2946.cf_bsw
#print axioms Found.Pnp2946.cf_msw
#print axioms Found.Pnp2946.cf_ccE
#print axioms Found.Pnp2946.cf_cons1
#print axioms Found.Pnp2946.cf_mkT
#print axioms Found.Pnp2946.cf_gT
#print axioms Found.Pnp2946.gT_ET
