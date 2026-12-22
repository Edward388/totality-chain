/-
  T330 piece 2445. found/Pnp2445 -- the evaluator step is polynomial-time computable (M8, evaluator step 2).

  On the encoded states ES (z = encS x st for some input x and machine state st) every component of the step gE of
  Pnp2444 is built from the CompF tools: the projections of the state and of the top stack frame (every stack and
  frame has the shape enc K (enc A (enc C [])) over a rest, stk_shape), tk, dp, lead, unary constants, the selector
  selE (Pnp1010.cf_sel) and enc. So cf_gE : CompF ES gE, and gE maps ES into ES (gE_ES, by gE_ok).
    * ES, stk_shape, es_E, es_E2, es_E3, es_t3, cf_kO, cf_vO, cf_cO, cf_sO, cf_xO, cf_top, cf_kd, cf_fa, cf_fc,
      cf_pop, cf_mkS, cf_gF, cf_gL, cf_gD, cf_gE, gE_ES.
  CIC dependence: none.
-/
import found.Pnp2444

namespace Found.Pnp2445

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf221 (IsE3 cf_snd cf_third)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (cf_sel)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2316 (St Fr)
open Found.Pnp2444

/-- The encoded states. -/
def ES (z : List Bool) : Prop := Exists fun x : List Bool => Exists fun st : St => z = encS x st

theorem stk_shape : forall stk : List Fr, Exists fun K : List Bool => Exists fun A : List Bool =>
    Exists fun C : List Bool => Exists fun rest : List Bool => stkE stk = enc (enc K (enc A (enc C []))) rest
  | [] => ⟨_, _, _, _, rfl⟩
  | .ng :: _ => ⟨_, _, _, _, rfl⟩
  | .lst (.an _) :: _ => ⟨_, _, _, _, rfl⟩
  | .lst (.orr _) :: _ => ⟨_, _, _, _, rfl⟩
  | .lst (.md _ _) :: _ => ⟨_, _, _, _, rfl⟩

theorem es_E (z : List Bool) (h : ES z) : IsE z := by
  have ⟨x, st, e⟩ := h
  exact ⟨_, _, e⟩

theorem es_E2 (z : List Bool) (h : ES z) : IsE2 z := by
  have ⟨x, st, e⟩ := h
  exact ⟨_, _, _, e⟩

theorem es_E3 (z : List Bool) (h : ES z) : IsE3 z := by
  have ⟨x, st, e⟩ := h
  exact ⟨_, _, _, _, e⟩

def t3 (z : List Bool) : List Bool := sE (sE (sE z))

theorem es_t3 (x : List Bool) (st : St) : t3 (encS x st) = enc (stkE st.stk) (enc x []) := by
  show sE (sE (sE (enc _ (enc _ (enc _ _))))) = _
  rw [sE_enc, sE_enc, sE_enc]

theorem cf_t3 : CompF ES t3 := by
  have c1 : CompF ES sE := cf_mono IsE ES sE cf_drop es_E
  have c2 : CompF ES (fun z => sE (sE z)) := cf_comp ES IsE sE sE c1 cf_drop (fun z h => by
    have ⟨x, st, e⟩ := h
    rw [e]
    show IsE (sE (enc _ (enc _ _)))
    rw [sE_enc]
    exact ⟨_, _, rfl⟩)
  exact cf_comp ES IsE _ sE c2 cf_drop (fun z h => by
    have ⟨x, st, e⟩ := h
    rw [e]
    show IsE (sE (sE (enc _ (enc _ (enc _ _)))))
    rw [sE_enc, sE_enc]
    exact ⟨_, _, rfl⟩)

theorem cf_kO : CompF ES kO := cf_mono IsE ES fE cf_fst es_E
theorem cf_vO : CompF ES vO := cf_mono IsE2 ES _ cf_snd es_E2
theorem cf_cO : CompF ES cO := cf_mono IsE3 ES _ cf_third es_E3

theorem cf_sO : CompF ES sO := cf_comp ES IsE t3 fE cf_t3 cf_fst (fun z h => by
  have ⟨x, st, e⟩ := h
  rw [e, es_t3]
  exact ⟨_, _, rfl⟩)

theorem cf_xO : CompF ES xO := cf_comp ES IsE2 t3 (fun w => fE (sE w)) cf_t3 cf_snd (fun z h => by
  have ⟨x, st, e⟩ := h
  rw [e, es_t3]
  exact ⟨_, _, _, rfl⟩)

theorem sO_stk (z : List Bool) (h : ES z) : Exists fun stk : List Fr => sO z = stkE stk := by
  have ⟨x, st, e⟩ := h
  rw [e]
  exact ⟨st.stk, (pjS _ _ _ _ _).2.2.2.1⟩

theorem cf_top : CompF ES (fun z => tO (sO z)) := cf_comp ES IsE sO fE cf_sO cf_fst (fun z h => by
  have ⟨stk, e⟩ := sO_stk z h
  rw [e]
  have ⟨K, A, C, rest, e2⟩ := stk_shape stk
  rw [e2]
  exact ⟨_, _, rfl⟩)

theorem top_shape (z : List Bool) (h : ES z) : Exists fun K : List Bool => Exists fun A : List Bool =>
    Exists fun C : List Bool => tO (sO z) = enc K (enc A (enc C [])) := by
  have ⟨stk, e⟩ := sO_stk z h
  rw [e]
  have ⟨K, A, C, rest, e2⟩ := stk_shape stk
  rw [e2]
  exact ⟨K, A, C, fE_enc _ _⟩

theorem cf_kd : CompF ES (fun z => kdO (sO z)) := cf_comp ES IsE _ fE cf_top cf_fst (fun z h => by
  have ⟨K, A, C, e⟩ := top_shape z h
  rw [e]
  exact ⟨_, _, rfl⟩)

theorem cf_fa : CompF ES (fun z => faO (sO z)) := cf_comp ES IsE2 _ (fun w => fE (sE w)) cf_top cf_snd (fun z h => by
  have ⟨K, A, C, e⟩ := top_shape z h
  rw [e]
  exact ⟨_, _, _, rfl⟩)

theorem cf_fc : CompF ES (fun z => fcO (sO z)) := cf_comp ES IsE3 _ (fun w => fE (sE (sE w))) cf_top cf_third (fun z h => by
  have ⟨K, A, C, e⟩ := top_shape z h
  rw [e]
  exact ⟨_, _, _, _, rfl⟩)

theorem cf_pop : CompF ES (fun z => popO (sO z)) := cf_comp ES IsE sO sE cf_sO cf_drop (fun z h => by
  have ⟨stk, e⟩ := sO_stk z h
  rw [e]
  have ⟨K, A, C, rest, e2⟩ := stk_shape stk
  rw [e2]
  exact ⟨_, _, rfl⟩)

section
variable {P : List Bool -> Prop}

theorem cf_mkS (k v c s x : List Bool -> List Bool) (ck : CompF P k) (cv : CompF P v) (cc : CompF P c) (cs : CompF P s)
    (cx : CompF P x) : CompF P (fun z => mkS (k z) (v z) (c z) (s z) (x z)) :=
  cf_cons2 P _ _ ck (cf_cons2 P _ _ cv (cf_cons2 P _ _ cc (cf_cons2 P _ _ cs (cf_cons2 P _ _ cx (cf_nil P)))))

theorem cf_leadOf (X : List Bool -> List Bool) (cX : CompF P X) : CompF P (fun z => tr (lead (X z))) :=
  cf_comp P (fun _ => True) X _ cX (Found.Owf308.cf_lead _) (fun _ _ => True.intro)

theorem cf_tkK (n : Nat) (X : List Bool -> List Bool) (cX : CompF P X) : CompF P (fun z => tk n (X z)) :=
  cf_tk2 P (fun _ => tr n) X (cf_const P (tr n)) cX (fun _ => n) (fun _ _ => rfl)

theorem cf_dpK (n : Nat) (X : List Bool -> List Bool) (cX : CompF P X) : CompF P (fun z => dp n (X z)) :=
  cf_dp2 P (fun _ => tr n) X (cf_const P (tr n)) cX (fun _ => n) (fun _ _ => rfl)

theorem cf_succ (n : List Bool -> Nat) (cn : CompF P (fun z => tr (n z))) : CompF P (fun z => tr (n z + 1)) :=
  cf_ext P _ _ (cf_app2 P _ _ (cf_one P) cn) (fun _ _ => rfl)

theorem cf_selK (X Y : List Bool -> List Bool) (x : List Bool -> Nat) (k : Nat) (cX : CompF P X) (cY : CompF P Y)
    (cx : CompF P (fun z => tr (x z))) : CompF P (fun z => selE (X z) (Y z) (x z) k) :=
  cf_sel P X Y x (fun _ => k) cX cY cx (cf_const P (tr k))

end

theorem cf_gF : CompF ES gF := by
  have cC := cf_cO
  have cS := cf_sO
  have cX := cf_xO
  have cL3 : CompF ES (fun z => tr (tk 3 (cO z)).length) := cf_lenOf ES _ (cf_tkK 3 _ cC)
  have cA1 : CompF ES (fun z => tr (lead (tk 1 (cO z)))) := cf_leadOf _ (cf_tkK 1 _ cC)
  have cA2 : CompF ES (fun z => tr (lead (tk 1 (dp 1 (cO z))))) := cf_leadOf _ (cf_tkK 1 _ (cf_dpK 1 _ cC))
  have cA3 : CompF ES (fun z => tr (lead (tk 1 (dp 2 (cO z))))) := cf_leadOf _ (cf_tkK 1 _ (cf_dpK 2 _ cC))
  have cR : CompF ES (fun z => dp 2 (cO z)) := cf_dpK 2 _ cC
  have cI : CompF ES (fun z => tr (lead (dp 2 (cO z)))) := cf_leadOf _ cR
  have cI1 : CompF ES (fun z => tr (lead (dp 2 (cO z)) + 1)) := cf_succ _ cI
  have cLR : CompF ES (fun z => tr (dp 2 (cO z)).length) := cf_lenOf ES _ cR
  have cDI : CompF ES (fun z => dp (lead (dp 2 (cO z)) + 1) (dp 2 (cO z))) :=
    cf_dp2 ES _ _ cI1 cR (fun z => lead (dp 2 (cO z)) + 1) (fun _ _ => rfl)
  have cDX : CompF ES (fun z => dp (lead (dp 2 (cO z))) (xO z)) :=
    cf_dp2 ES _ _ cI cX (fun z => lead (dp 2 (cO z))) (fun _ _ => rfl)
  have cBit : CompF ES (fun z => tr (lead (tk 1 (dp (lead (dp 2 (cO z))) (xO z))))) := cf_leadOf _ (cf_tkK 1 _ cDX)
  have cErrX : CompF ES (fun z => mkS (tr 4) [] (xO z) (sO z) (xO z)) :=
    cf_mkS _ _ _ _ _ (cf_const ES (tr 4)) (cf_nil ES) cX cS cX
  have cErrR : CompF ES (fun z => mkS (tr 4) [] (dp 2 (cO z)) (sO z) (xO z)) :=
    cf_mkS _ _ _ _ _ (cf_const ES (tr 4)) (cf_nil ES) cR cS cX
  have cVar : CompF ES (fun z => selE (mkS (tr 2) (tr (lead (tk 1 (dp (lead (dp 2 (cO z))) (xO z)))))
      (dp (lead (dp 2 (cO z)) + 1) (dp 2 (cO z))) (sO z) (xO z)) (mkS (tr 4) [] (dp 2 (cO z)) (sO z) (xO z))
      (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)).length) :=
    cf_sel ES _ _ _ _ (cf_mkS _ _ _ _ _ (cf_const ES (tr 2)) cBit cDI cS cX) cErrR cI1 cLR
  have cNeg : CompF ES (fun z => mkS (tr 0) [] (dp 2 (cO z)) (enc (frE .ng) (sO z)) (xO z)) :=
    cf_mkS _ _ _ _ _ (cf_const ES (tr 0)) (cf_nil ES) cR (cf_cons2 ES _ _ (cf_const ES _) cS) cX
  have cD3 : CompF ES (fun z => dp 3 (cO z)) := cf_dpK 3 _ cC
  have cAnd : CompF ES (fun z => mkS (tr 1) [] (dp 3 (cO z)) (enc (frE (.lst (.an true))) (sO z)) (xO z)) :=
    cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cD3 (cf_cons2 ES _ _ (cf_const ES _) cS) cX
  have cOr : CompF ES (fun z => mkS (tr 1) [] (dp 3 (cO z)) (enc (frE (.lst (.orr false))) (sO z)) (xO z)) :=
    cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cD3 (cf_cons2 ES _ _ (cf_const ES _) cS) cX
  have cFr : CompF ES (fun z => enc (enc (tr 3) (enc (tr (lead (dp 2 (cO z)))) (enc (tr 0) []))) (sO z)) :=
    cf_cons2 ES _ _ (cf_cons2 ES _ _ (cf_const ES (tr 3)) (cf_cons2 ES _ _ cI (cf_cons2 ES _ _ (cf_const ES (tr 0))
      (cf_nil ES)))) cS
  have cMd : CompF ES (fun z => selE (mkS (tr 1) [] (dp (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)))
      (enc (enc (tr 3) (enc (tr (lead (dp 2 (cO z)))) (enc (tr 0) []))) (sO z)) (xO z))
      (mkS (tr 4) [] (dp 2 (cO z)) (sO z) (xO z)) (lead (dp 2 (cO z)) + 1) (dp 2 (cO z)).length) :=
    cf_sel ES _ _ _ _ (cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cDI cFr cX) cErrR cI1 cLR
  have s1 := cf_selK _ _ _ 0 cVar cNeg cA2
  have s2 := cf_selK _ _ _ 0 cAnd cOr cA3
  have s3 := cf_selK _ _ _ 2 cErrX s2 cL3
  have s4 := cf_selK _ _ _ 0 s3 cMd cA2
  have s5 := cf_selK _ _ _ 0 s1 s4 cA1
  exact cf_ext ES _ gF (cf_selK _ _ _ 1 cErrX s5 cL3) (fun _ _ => rfl)

theorem cf_gL : CompF ES gL := by
  have cC := cf_cO
  have cS := cf_sO
  have cX := cf_xO
  have cD1 : CompF ES (fun z => dp 1 (cO z)) := cf_dpK 1 _ cC
  have cKd : CompF ES (fun z => tr (kdO (sO z)).length) := cf_lenOf ES _ cf_kd
  have cE0 := cf_mkS _ _ _ _ _ (cf_const ES (tr 4)) (cf_nil ES) (cf_nil ES) cS cX
  have cEng := cf_mkS _ _ _ _ _ (cf_const ES (tr 4)) (cf_nil ES) cD1 cf_pop cX
  have cCl : CompF ES (fun z => selE (faO (sO z)) (tk 1 (fcO (sO z))) (kdO (sO z)).length 2) :=
    cf_selK _ _ _ 2 cf_fa (cf_tkK 1 _ cf_fc) cKd
  have cDN := cf_mkS _ _ _ _ _ (cf_const ES (tr 2)) cCl cD1 cf_pop cX
  have cES := cf_mkS _ _ _ _ _ (cf_const ES (tr 4)) (cf_nil ES) cD1 cS cX
  have cT1 := cf_mkS _ _ _ _ _ (cf_const ES (tr 0)) (cf_nil ES) cD1 cS cX
  have s1 := cf_selK _ _ _ 3 cDN cES cKd
  have s2 := cf_selK _ _ _ 0 cEng s1 cKd
  have s3 := cf_selK _ _ _ 0 s2 cT1 (cf_leadOf _ (cf_tkK 1 _ cC))
  exact cf_ext ES _ gL (cf_selK _ _ _ 0 cE0 s3 (cf_lenOf ES _ (cf_tkK 1 _ cC))) (fun _ _ => rfl)

theorem cf_gD : CompF ES gD := by
  have cC := cf_cO
  have cS := cf_sO
  have cX := cf_xO
  have cV := cf_vO
  have cLV : CompF ES (fun z => tr (vO z).length) := cf_lenOf ES _ cV
  have cKd : CompF ES (fun z => tr (kdO (sO z)).length) := cf_lenOf ES _ cf_kd
  have cNot : CompF ES (fun z => dp (vO z).length [true]) := cf_dp2 ES _ _ cLV (cf_const ES [true]) (fun z => (vO z).length) (fun _ _ => rfl)
  have cNg := cf_mkS _ _ _ _ _ (cf_const ES (tr 2)) cNot cC cf_pop cX
  have cAnV : CompF ES (fun z => tk (vO z).length (faO (sO z))) := cf_tk2 ES _ _ cLV cf_fa (fun z => (vO z).length) (fun _ _ => rfl)
  have cAnF : CompF ES (fun z => enc (enc (tr 1) (enc (tk (vO z).length (faO (sO z))) (enc [] []))) (popO (sO z))) :=
    cf_cons2 ES _ _ (cf_cons2 ES _ _ (cf_const ES (tr 1)) (cf_cons2 ES _ _ cAnV (cf_cons2 ES _ _ (cf_nil ES) (cf_nil ES)))) cf_pop
  have cAn := cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cC cAnF cX
  have cOrV : CompF ES (fun z => tk 1 (faO (sO z) ++ vO z)) := cf_tkK 1 _ (cf_app2 ES _ _ cf_fa cV)
  have cOrF : CompF ES (fun z => enc (enc (tr 2) (enc (tk 1 (faO (sO z) ++ vO z)) (enc [] []))) (popO (sO z))) :=
    cf_cons2 ES _ _ (cf_cons2 ES _ _ (cf_const ES (tr 2)) (cf_cons2 ES _ _ cOrV (cf_cons2 ES _ _ (cf_nil ES) (cf_nil ES)))) cf_pop
  have cOr := cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cC cOrF cX
  have cLa : CompF ES (fun z => tr (faO (sO z)).length) := cf_lenOf ES _ cf_fa
  have cLc1 : CompF ES (fun z => tr ((fcO (sO z)).length + 1)) := cf_succ _ (cf_lenOf ES _ cf_fc)
  have cTc : CompF ES (fun z => true :: fcO (sO z)) := cf_ext ES _ _ (cf_app2 ES _ _ (cf_one ES) cf_fc) (fun _ _ => rfl)
  have cInc : CompF ES (fun z => incC (sO z)) :=
    cf_ext ES _ _ (cf_sel ES _ _ _ _ (cf_sel ES _ _ _ _ (cf_nil ES) cTc cLa cLc1) cTc cLc1 cLa) (fun _ _ => rfl)
  have cNc : CompF ES (fun z => selE (incC (sO z)) (fcO (sO z)) 1 (vO z).length) :=
    cf_sel ES _ _ (fun _ => 1) _ cInc cf_fc (cf_one ES) cLV
  have cMdF : CompF ES (fun z => enc (enc (tr 3) (enc (faO (sO z)) (enc (selE (incC (sO z)) (fcO (sO z)) 1 (vO z).length) [])))
      (popO (sO z))) :=
    cf_cons2 ES _ _ (cf_cons2 ES _ _ (cf_const ES (tr 3)) (cf_cons2 ES _ _ cf_fa (cf_cons2 ES _ _ cNc (cf_nil ES)))) cf_pop
  have cMd := cf_mkS _ _ _ _ _ (cf_const ES (tr 1)) (cf_nil ES) cC cMdF cX
  have cDn := cf_mkS _ _ _ _ _ (cf_const ES (tr 3)) cV cC cS cX
  have s1 := cf_selK _ _ _ 3 cMd cDn cKd
  have s2 := cf_selK _ _ _ 2 cOr s1 cKd
  have s3 := cf_selK _ _ _ 1 cAn s2 cKd
  exact cf_ext ES _ gD (cf_selK _ _ _ 0 cNg s3 cKd) (fun _ _ => rfl)

theorem cf_gE : CompF ES gE := by
  have cK : CompF ES (fun z => tr (kO z).length) := cf_lenOf ES _ cf_kO
  have s1 := cf_selK _ _ _ 2 cf_gD (cf_id ES) cK
  have s2 := cf_selK _ _ _ 1 cf_gL s1 cK
  exact cf_ext ES _ gE (cf_selK _ _ _ 0 cf_gF s2 cK) (fun _ _ => rfl)

theorem gE_ES (z : List Bool) (h : ES z) : ES (gE z) := by
  have ⟨x, st, e⟩ := h
  rw [e, gE_ok]
  exact ⟨x, _, rfl⟩

end Found.Pnp2445

#print axioms Found.Pnp2445.stk_shape
#print axioms Found.Pnp2445.es_E
#print axioms Found.Pnp2445.es_E2
#print axioms Found.Pnp2445.es_E3
#print axioms Found.Pnp2445.es_t3
#print axioms Found.Pnp2445.cf_t3
#print axioms Found.Pnp2445.cf_kO
#print axioms Found.Pnp2445.cf_vO
#print axioms Found.Pnp2445.cf_cO
#print axioms Found.Pnp2445.cf_sO
#print axioms Found.Pnp2445.cf_xO
#print axioms Found.Pnp2445.sO_stk
#print axioms Found.Pnp2445.cf_top
#print axioms Found.Pnp2445.top_shape
#print axioms Found.Pnp2445.cf_kd
#print axioms Found.Pnp2445.cf_fa
#print axioms Found.Pnp2445.cf_fc
#print axioms Found.Pnp2445.cf_pop
#print axioms Found.Pnp2445.cf_mkS
#print axioms Found.Pnp2445.cf_leadOf
#print axioms Found.Pnp2445.cf_tkK
#print axioms Found.Pnp2445.cf_dpK
#print axioms Found.Pnp2445.cf_succ
#print axioms Found.Pnp2445.cf_selK
#print axioms Found.Pnp2445.cf_gF
#print axioms Found.Pnp2445.cf_gL
#print axioms Found.Pnp2445.cf_gD
#print axioms Found.Pnp2445.cf_gE
#print axioms Found.Pnp2445.gE_ES
