/-
  T330 piece 2957. found/Pnp2957 -- cell 3, step C3-7 (s2e-3): the capped restriction step gT3 is polynomial-time
  computable. ET8 z: z has the eight-field shape mk8 of Pnp2956. On ET8 the eight projections are CompF (cq0..cq7,
  by fE and sE through the shapes shp0..shp7), the nine-way selection is CompF when its parts are (cf_sw9, from
  Pnp2445.cf_selK), and with the selections of Pnp2946 (cf_bsw, cf_msw, cf_ccE, cf_cons1) the field maps nTag3, nJ3,
  nM3, nE3 and the whole step gT3 are CompF on ET8 (cf_gT3); gT3 keeps the shape (gT3_ET).
    * ET8, shp0..shp7, cd1..cd7, cq0..cq7, cf_sw9, cf_mk8, L0..L6, K, cf_tag3, cf_j3, cf_m3, cf_c3, cf_e3, cf_gT3, gT3_ET.
  CIC dependence: none.
-/
import found.Pnp2956
import found.Pnp2946
namespace Found.Pnp2957
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_selK cf_dpK)
open Found.Pnp2946 (cf_bsw cf_msw cf_ccE cf_cons1)
open Found.Pnp2945 (ccE)
open Found.Pnp2956

/-- the eight-field states. -/
def ET8 (z : List Bool) : Prop :=
  Exists fun t => Exists fun j => Exists fun m => Exists fun nn => Exists fun kk => Exists fun a => Exists fun r =>
    Exists fun o => z = mk8 t j m nn kk a r o

theorem shp0 (z : List Bool) (h : ET8 z) : IsE (z) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))))
  exact ⟨_, _, rfl⟩

theorem shp1 (z : List Bool) (h : ET8 z) : IsE (sE (z)) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o []))))))))))
  rw [sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp2 (z : List Bool) (h : ET8 z) : IsE (sE (sE (z))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))))))
  rw [sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp3 (z : List Bool) (h : ET8 z) : IsE (sE (sE (sE (z)))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o []))))))))))))
  rw [sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp4 (z : List Bool) (h : ET8 z) : IsE (sE (sE (sE (sE (z))))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp5 (z : List Bool) (h : ET8 z) : IsE (sE (sE (sE (sE (sE (z)))))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o []))))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp6 (z : List Bool) (h : ET8 z) : IsE (sE (sE (sE (sE (sE (sE (z))))))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem shp7 (z : List Bool) (h : ET8 z) : IsE (sE (sE (sE (sE (sE (sE (sE (z)))))))) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  show IsE (sE (sE (sE (sE (sE (sE (sE ((enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o []))))))))))))))))
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩

theorem cd1 : CompF ET8 (fun z => sE z) := cf_mono IsE ET8 sE cf_drop shp0
theorem cd2 : CompF ET8 (fun z => sE (sE (z))) := cf_comp ET8 IsE (fun z => sE (z)) sE cd1 cf_drop shp1
theorem cd3 : CompF ET8 (fun z => sE (sE (sE (z)))) := cf_comp ET8 IsE (fun z => sE (sE (z))) sE cd2 cf_drop shp2
theorem cd4 : CompF ET8 (fun z => sE (sE (sE (sE (z))))) := cf_comp ET8 IsE (fun z => sE (sE (sE (z)))) sE cd3 cf_drop shp3
theorem cd5 : CompF ET8 (fun z => sE (sE (sE (sE (sE (z)))))) := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (z))))) sE cd4 cf_drop shp4
theorem cd6 : CompF ET8 (fun z => sE (sE (sE (sE (sE (sE (z))))))) := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (sE (z)))))) sE cd5 cf_drop shp5
theorem cd7 : CompF ET8 (fun z => sE (sE (sE (sE (sE (sE (sE (z)))))))) := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (sE (sE (z))))))) sE cd6 cf_drop shp6

theorem cq0 : CompF ET8 q0 := cf_mono IsE ET8 fE cf_fst shp0
theorem cq1 : CompF ET8 q1 := cf_comp ET8 IsE (fun z => sE (z)) fE cd1 cf_fst shp1
theorem cq2 : CompF ET8 q2 := cf_comp ET8 IsE (fun z => sE (sE (z))) fE cd2 cf_fst shp2
theorem cq3 : CompF ET8 q3 := cf_comp ET8 IsE (fun z => sE (sE (sE (z)))) fE cd3 cf_fst shp3
theorem cq4 : CompF ET8 q4 := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (z))))) fE cd4 cf_fst shp4
theorem cq5 : CompF ET8 q5 := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (sE (z)))))) fE cd5 cf_fst shp5
theorem cq6 : CompF ET8 q6 := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (sE (sE (z))))))) fE cd6 cf_fst shp6
theorem cq7 : CompF ET8 q7 := cf_comp ET8 IsE (fun z => sE (sE (sE (sE (sE (sE (sE (z)))))))) fE cd7 cf_fst shp7

section
variable {P : List Bool -> Prop}

theorem cf_sw9 (A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Bool -> List Bool) (t : List Bool -> Nat) (c0 : CompF P A0)
    (c1 : CompF P A1) (c2 : CompF P A2) (c3 : CompF P A3) (c4 : CompF P A4) (c5 : CompF P A5) (c6 : CompF P A6)
    (c7 : CompF P A7) (c8 : CompF P A8) (ct : CompF P (fun z => tr (t z))) :
    CompF P (fun z => sw9 (A0 z) (A1 z) (A2 z) (A3 z) (A4 z) (A5 z) (A6 z) (A7 z) (A8 z) (t z)) :=
  cf_ext P _ _ (cf_selK _ _ t 0 c0 (cf_selK _ _ t 1 c1 (cf_selK _ _ t 2 c2 (cf_selK _ _ t 3 c3 (cf_selK _ _ t 4 c4 (cf_selK _ _ t 5 c5 (cf_selK _ _ t 6 c6 (cf_selK _ _ t 7 c7 (c8) ct) ct) ct) ct) ct) ct) ct) ct) (fun _ _ => rfl)

theorem cf_mk8 (t j m nn kk a r o : List Bool -> List Bool) (ct : CompF P t) (cj : CompF P j) (cm : CompF P m)
    (cn : CompF P nn) (ck : CompF P kk) (ca : CompF P a) (cr : CompF P r) (co : CompF P o) :
    CompF P (fun z => mk8 (t z) (j z) (m z) (nn z) (kk z) (a z) (r z) (o z)) :=
  cf_cons2 P _ _ ct (cf_cons2 P _ _ cj (cf_cons2 P _ _ cm (cf_cons2 P _ _ cn (cf_cons2 P _ _ ck (cf_cons2 P _ _ ca
    (cf_cons2 P _ _ cr (cf_cons2 P _ _ co (cf_nil P))))))))

end

theorem L0 : CompF ET8 (fun z => tr (q0 z).length) := cf_lenOf ET8 _ cq0
theorem L1 : CompF ET8 (fun z => tr (q1 z).length) := cf_lenOf ET8 _ cq1
theorem L2 : CompF ET8 (fun z => tr (q2 z).length) := cf_lenOf ET8 _ cq2
theorem L4 : CompF ET8 (fun z => tr (q4 z).length) := cf_lenOf ET8 _ cq4
theorem L6 : CompF ET8 (fun z => tr (q6 z).length) := cf_lenOf ET8 _ cq6
theorem K (l : List Bool) : CompF ET8 (fun _ => l) := cf_const ET8 l

theorem cf_tag3 : CompF ET8 (fun z => nTag3 (q0 z).length (q4 z).length (q2 z).length (q6 z)) :=
  cf_ext ET8 _ _ (cf_sw9 _ _ _ _ _ _ _ _ _ (fun z => (q0 z).length)
    (cf_bsw _ _ _ (K (tr 1)) (K (tr 2)) cq6)
    (cf_bsw _ _ _ (cf_selK _ _ (fun z => (q4 z).length) 0 (K (tr 8)) (K (tr 7)) L4) (K (tr 0)) cq6)
    (cf_bsw _ _ _ (K (tr 3)) (K (tr 4)) cq6) (K (tr 6))
    (cf_bsw _ _ _ (K (tr 6)) (K (tr 5)) cq6) (cf_bsw _ _ _ (K (tr 6)) (K (tr 5)) cq6)
    (cf_bsw _ _ _ (K (tr 6)) (K (tr 0)) cq6)
    (cf_bsw _ _ _ (K (tr 6)) (cf_msw _ _ _ (fun z => (q2 z).length) (K (tr 8)) (K (tr 8)) (K (tr 7)) L2) cq6)
    (cf_bsw _ _ _ (K (tr 6)) (K (tr 8)) cq6) L0) (fun _ _ => rfl)

theorem cf_j3 : CompF ET8 (fun z => nJ3 (q0 z).length (q2 z).length (q1 z) (q6 z)) :=
  cf_ext ET8 _ _ (cf_sw9 _ _ _ _ _ _ _ _ _ (fun z => (q0 z).length) (K []) (K []) (K []) (K []) (K []) (K []) (K [])
    (cf_bsw _ _ _ (K []) (cf_msw _ _ _ (fun z => (q2 z).length) (K []) (K []) (cf_cons1 _ cq1) L2) cq6) (K []) L0)
    (fun _ _ => rfl)

theorem cf_m3 : CompF ET8 (fun z => nM3 (q0 z).length (q4 z).length (q2 z).length (q2 z) (q3 z) (q4 z) (q6 z)) :=
  cf_ext ET8 _ _ (cf_sw9 _ _ _ _ _ _ _ _ _ (fun z => (q0 z).length) (K [])
    (cf_bsw _ _ _ (cf_selK _ _ (fun z => (q4 z).length) 0 cq3 cq4 L4) (K []) cq6) (K []) (K []) (K []) (K []) (K [])
    (cf_bsw _ _ _ (K []) (cf_msw _ _ _ (fun z => (q2 z).length) cq3 cq3 (cf_dpK 1 _ cq2) L2) cq6)
    (cf_bsw _ _ _ (K []) (cf_dpK 1 _ cq2) cq6) L0) (fun _ _ => rfl)

theorem cf_c3 : CompF ET8 (fun z => ccE (q5 z) (q1 z).length) := cf_ccE _ _ cq5 L1

theorem cf_e3 : CompF ET8 (fun z => nE3 (q0 z).length (q1 z).length (q2 z).length (q4 z).length (q5 z) (q6 z)) :=
  cf_ext ET8 _ _ (cf_sw9 _ _ _ _ _ _ _ _ _ (fun z => (q0 z).length) (K [])
    (cf_bsw _ _ _ (cf_selK _ _ (fun z => (q4 z).length) 0 (K [false, false]) (K []) L4) (K [false, true]) cq6) (K [])
    (cf_bsw _ _ _ (K [true, false, false]) (K [true, false, true]) cq6)
    (cf_bsw _ _ _ (K [true, false, true]) (K [true, true, true]) cq6)
    (cf_bsw _ _ _ (K [false]) (K [true]) cq6) (cf_bsw _ _ _ (K [false]) (K [true]) cq6)
    (cf_bsw _ _ _ (cf_msw _ _ _ (fun z => (q2 z).length) (K []) cf_c3 cf_c3 L2)
      (cf_msw _ _ _ (fun z => (q2 z).length) (K []) (K [false, false]) (K []) L2) cq6)
    (cf_bsw _ _ _ (K [false]) (cf_msw _ _ _ (fun z => (q2 z).length) (K []) (K [true]) (K [true]) L2) cq6) L0)
    (fun _ _ => rfl)

theorem cf_gT3 : CompF ET8 gT3 :=
  cf_ext ET8 _ gT3 (cf_selK _ _ (fun z => (q6 z).length) 0 (cf_id ET8)
    (cf_mk8 _ _ _ _ _ _ _ _ cf_tag3 cf_j3 cf_m3 cq3 cq4 cq5 (cf_dpK 1 _ cq6) (cf_app2 ET8 _ _ cq7 cf_e3)) L6) (fun _ _ => rfl)

/-- the step keeps the shape. -/
theorem gT3_ET (z : List Bool) (h : ET8 z) : ET8 (gT3 z) := by
  have ⟨t, j, m, nn, kk, a, r, o, e⟩ := h
  rw [e]
  cases r with
  | nil => rw [gT3_nil]; exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | cons b r =>
    unfold gT3
    have hp := pj8 t j m nn kk a (b :: r) o
    rw [hp.2.2.2.2.2.2.1, Found.Pnp241.sel_gt _ _ (b :: r).length 0 (Nat.zero_lt_succ r.length)]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

end Found.Pnp2957

#print axioms Found.Pnp2957.shp0
#print axioms Found.Pnp2957.shp1
#print axioms Found.Pnp2957.shp2
#print axioms Found.Pnp2957.shp3
#print axioms Found.Pnp2957.shp4
#print axioms Found.Pnp2957.shp5
#print axioms Found.Pnp2957.shp6
#print axioms Found.Pnp2957.shp7
#print axioms Found.Pnp2957.cd1
#print axioms Found.Pnp2957.cd2
#print axioms Found.Pnp2957.cd3
#print axioms Found.Pnp2957.cd4
#print axioms Found.Pnp2957.cd5
#print axioms Found.Pnp2957.cd6
#print axioms Found.Pnp2957.cd7
#print axioms Found.Pnp2957.cq0
#print axioms Found.Pnp2957.cq1
#print axioms Found.Pnp2957.cq2
#print axioms Found.Pnp2957.cq3
#print axioms Found.Pnp2957.cq4
#print axioms Found.Pnp2957.cq5
#print axioms Found.Pnp2957.cq6
#print axioms Found.Pnp2957.cq7
#print axioms Found.Pnp2957.cf_sw9
#print axioms Found.Pnp2957.cf_mk8
#print axioms Found.Pnp2957.L0
#print axioms Found.Pnp2957.L1
#print axioms Found.Pnp2957.L2
#print axioms Found.Pnp2957.L4
#print axioms Found.Pnp2957.L6
#print axioms Found.Pnp2957.K
#print axioms Found.Pnp2957.cf_tag3
#print axioms Found.Pnp2957.cf_j3
#print axioms Found.Pnp2957.cf_m3
#print axioms Found.Pnp2957.cf_c3
#print axioms Found.Pnp2957.cf_e3
#print axioms Found.Pnp2957.cf_gT3
#print axioms Found.Pnp2957.gT3_ET
