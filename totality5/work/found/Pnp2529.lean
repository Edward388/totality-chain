/-
  T330 piece 2529. found/Pnp2529 -- chain 6-7, RedPP step 2: the Tseitin translation of a whole circuit.
  A circuit (Pnp679) is a list of wires, each a formula over the inputs (.inl i) and the earlier wires (.inr u). Wire
  w is first clipped (clip w: a reference to a wire u >= w becomes the constant false, which is what evalC reads past
  the end), then translated by Pnp2527.ts, and its output literal is tied to the wire variable (2, w) by two clauses
  (eqCl). tsC threads the node counter through the wires.
    * soundness (tsC_sound): an assignment with alpha (3, 0) = false that satisfies tsC C 0 k gives every wire
      variable (2, u), u < |C|, the value of wire u of the circuit on the input read from tag 0;
    * completeness (tsC_comp): for every assignment with alpha (3, 0) = false, the wire and node variables can be set,
      leaving tag 0 and (3, 0) alone, so that tsC C 0 k holds.
    * clip, WV, wv_clip, ev_clip, eqCl, tsC, Vw, CnfP, ClP, vw_mono, clP_mono, cnfP_mono, cnfP_app, cnfP_agree,
      clP_agree, litP_agree, lv_vw, c_vw, z_vw,
      ts_vw, upd2, upd2_same, upd2_other, eq_sound, eq_rev, tsC_sound, tsC_comp.
  CIC dependence: none.
-/
import found.Pnp2527
import found.Pnp2519
namespace Found.Pnp2529
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2519 (ltB ltB_t ltB_f rdW_ge rdW_last)
open Found.Pnp2527 (ng lv ts cnfT_app lit_ng band_t ts_sound ts_comp ts_ge beqN beqN_self beqN_lt eq_beqN
  Agree Below evV_cong)

/-- References to wires u >= w become the constant false. -/
def clip (w : Nat) : FmV (Sum Nat Nat) -> FmV (Sum Nat Nat)
  | .var (.inl i) => .var (.inl i)
  | .var (.inr u) => cond (ltB u w) (.var (.inr u)) (.cst false)
  | .cst b => .cst b
  | .neg f => .neg (clip w f)
  | .and f g => .and (clip w f) (clip w g)
  | .or f g => .or (clip w f) (clip w g)

/-- All wire references are below w. -/
def WV (w : Nat) : FmV (Sum Nat Nat) -> Prop
  | .var (.inl _) => True
  | .var (.inr u) => u < w
  | .cst _ => True
  | .neg f => WV w f
  | .and f g => WV w f /\ WV w g
  | .or f g => WV w f /\ WV w g

theorem wv_clip (w : Nat) : forall f : FmV (Sum Nat Nat), WV w (clip w f)
  | .var (.inl _) => trivial
  | .var (.inr u) => by
    show WV w (cond (ltB u w) (.var (.inr u)) (.cst false))
    cases h : ltB u w with
    | true => exact ltB_t u w h
    | false => trivial
  | .cst _ => trivial
  | .neg f => wv_clip w f
  | .and f g => ⟨wv_clip w f, wv_clip w g⟩
  | .or f g => ⟨wv_clip w f, wv_clip w g⟩

/-- Reading the earlier wires from an assignment that agrees with them gives the circuit value. -/
theorem ev_clip (x : Nat -> Bool) (vs : List Bool) (p : Sum Nat Nat -> Bool) (hi : forall i, p (.inl i) = x i)
    (hw : forall u, u < vs.length -> p (.inr u) = rdW vs u) :
    forall f : FmV (Sum Nat Nat), evV p (clip vs.length f) = evV (rdV x vs) f
  | .var (.inl i) => hi i
  | .var (.inr u) => by
    show evV p (cond (ltB u vs.length) (.var (.inr u)) (.cst false)) = rdW vs u
    cases h : ltB u vs.length with
    | true => exact hw u (ltB_t u vs.length h)
    | false => exact (rdW_ge vs u (ltB_f u vs.length h)).symm
  | .cst _ => rfl
  | .neg f => congrArg (fun b => !b) (ev_clip x vs p hi hw f)
  | .and f g => by
    show (evV p (clip vs.length f) && evV p (clip vs.length g)) = (evV (rdV x vs) f && evV (rdV x vs) g)
    rw [ev_clip x vs p hi hw f, ev_clip x vs p hi hw g]
  | .or f g => by
    show (evV p (clip vs.length f) || evV p (clip vs.length g)) = (evV (rdV x vs) f || evV (rdV x vs) g)
    rw [ev_clip x vs p hi hw f, ev_clip x vs p hi hw g]

/-- The wire variable (2, w) equals the literal l. -/
def eqCl (w : Nat) (l : Lit) : List (List Lit) := [[(false, (2, w)), l], [(true, (2, w)), ng l]]

/-- The Tseitin translation of the wires C, the first of them being wire w, with node counter k. -/
def tsC : Circ -> Nat -> Nat -> List (List Lit)
  | [], _, _ => []
  | f :: C, w, k => (ts (clip w f) k).1 ++ (eqCl w (ts (clip w f) k).2.1 ++ tsC C (w + 1) (ts (clip w f) k).2.2)

/-- Variables allowed in the clauses of wire w: nodes below k, wires below w + 1. -/
def Vw (k w : Nat) (v : Prod Nat Nat) : Prop := (v.1 = 1 -> v.2 < k) /\ (v.1 = 2 -> v.2 < w)

def ClP (P : Prod Nat Nat -> Prop) : List Lit -> Prop
  | [] => True
  | l :: c => P l.2 /\ ClP P c

def CnfP (P : Prod Nat Nat -> Prop) : List (List Lit) -> Prop
  | [] => True
  | c :: f => ClP P c /\ CnfP P f

theorem vw_mono {k k' w w' : Nat} (h1 : k <= k') (h2 : w <= w') (v : Prod Nat Nat) (h : Vw k w v) : Vw k' w' v :=
  ⟨fun e => Nat.lt_of_lt_of_le (h.1 e) h1, fun e => Nat.lt_of_lt_of_le (h.2 e) h2⟩

theorem clP_mono {P Q : Prod Nat Nat -> Prop} (h : forall v, P v -> Q v) : forall c : List Lit, ClP P c -> ClP Q c
  | [], _ => trivial
  | l :: c, hc => ⟨h l.2 hc.1, clP_mono h c hc.2⟩

theorem cnfP_mono {P Q : Prod Nat Nat -> Prop} (h : forall v, P v -> Q v) : forall f : List (List Lit), CnfP P f -> CnfP Q f
  | [], _ => trivial
  | c :: f, hf => ⟨clP_mono h c hf.1, cnfP_mono h f hf.2⟩

theorem cnfP_app (P : Prod Nat Nat -> Prop) : forall A B : List (List Lit), CnfP P A -> CnfP P B -> CnfP P (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, cnfP_app P A B hA.2 hB⟩

theorem litP_agree {P : Prod Nat Nat -> Prop} {a b : Prod Nat Nat -> Bool} (g : forall v, P v -> a v = b v) (l : Lit)
    (h : P l.2) : litT a l = litT b l := by
  show cond l.1 (a l.2) (!a l.2) = cond l.1 (b l.2) (!b l.2)
  rw [g l.2 h]

theorem clP_agree {P : Prod Nat Nat -> Prop} {a b : Prod Nat Nat -> Bool} (g : forall v, P v -> a v = b v) :
    forall c : List Lit, ClP P c -> clT a c = clT b c
  | [], _ => rfl
  | l :: c, h => by
    show (litT a l || clT a c) = (litT b l || clT b c)
    rw [litP_agree g l h.1, clP_agree g c h.2]

theorem cnfP_agree {P : Prod Nat Nat -> Prop} {a b : Prod Nat Nat -> Bool} (g : forall v, P v -> a v = b v) :
    forall f : List (List Lit), CnfP P f -> cnfT a f = cnfT b f
  | [], _ => rfl
  | c :: f, h => by
    show (clT a c && cnfT a f) = (clT b c && cnfT b f)
    rw [clP_agree g c h.1, cnfP_agree g f h.2]

theorem lv_vw (k w : Nat) : forall v : Sum Nat Nat, WV w (.var v) -> Vw k w (lv v)
  | .inl _, _ => ⟨fun e => Nat.noConfusion e, fun e => Nat.noConfusion e⟩
  | .inr _, h => ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun _ => h⟩

theorem c_vw (k w : Nat) : Vw k w (3, 0) :=
  ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))⟩

theorem z_vw (m w : Nat) : Vw (m + 1) w (1, m) := ⟨fun _ => Nat.lt_succ_self m, fun e => Nat.noConfusion (Nat.succ.inj e)⟩

/-- **The clauses of ts f k use only nodes below the next counter and wires below w.** -/
theorem ts_vw (w : Nat) : forall (f : FmV (Sum Nat Nat)) (k : Nat), WV w f ->
    CnfP (Vw (ts f k).2.2 w) (ts f k).1 /\ Vw (ts f k).2.2 w (ts f k).2.1.2
  | .var v, k, h => ⟨trivial, lv_vw k w v h⟩
  | .cst _, k, _ => ⟨trivial, c_vw k w⟩
  | .neg f, k, h => ts_vw w f k h
  | .and f g, k, h => by
    have hf := ts_vw w f k h.1
    have hg := ts_vw w g (ts f k).2.2 h.2
    have m1 : (ts f k).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_trans (ts_ge g _) (Nat.le_succ _)
    have m2 : (ts g (ts f k).2.2).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_succ _
    have pf := vw_mono m1 (Nat.le_refl w) _ hf.2
    have pg := vw_mono m2 (Nat.le_refl w) _ hg.2
    have zb := z_vw (ts g (ts f k).2.2).2.2 w
    refine ⟨cnfP_app _ _ _ (cnfP_mono (vw_mono m1 (Nat.le_refl w)) _ hf.1)
      (cnfP_app _ _ _ (cnfP_mono (vw_mono m2 (Nat.le_refl w)) _ hg.1) ?_), zb⟩
    exact ⟨⟨zb, pf, trivial⟩, ⟨zb, pg, trivial⟩, ⟨zb, pf, pg, trivial⟩, trivial⟩
  | .or f g, k, h => by
    have hf := ts_vw w f k h.1
    have hg := ts_vw w g (ts f k).2.2 h.2
    have m1 : (ts f k).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_trans (ts_ge g _) (Nat.le_succ _)
    have m2 : (ts g (ts f k).2.2).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_succ _
    have pf := vw_mono m1 (Nat.le_refl w) _ hf.2
    have pg := vw_mono m2 (Nat.le_refl w) _ hg.2
    have zb := z_vw (ts g (ts f k).2.2).2.2 w
    refine ⟨cnfP_app _ _ _ (cnfP_mono (vw_mono m1 (Nat.le_refl w)) _ hf.1)
      (cnfP_app _ _ _ (cnfP_mono (vw_mono m2 (Nat.le_refl w)) _ hg.1) ?_), zb⟩
    exact ⟨⟨zb, pf, trivial⟩, ⟨zb, pg, trivial⟩, ⟨zb, pf, pg, trivial⟩, trivial⟩

/-- Set the wire variable (2, w) to c. -/
def upd2 (a : Prod Nat Nat -> Bool) (w : Nat) (c : Bool) (v : Prod Nat Nat) : Bool :=
  cond (beqN v.1 2 && beqN v.2 w) c (a v)

theorem upd2_same (a : Prod Nat Nat -> Bool) (w : Nat) (c : Bool) : upd2 a w c (2, w) = c := by
  show cond (beqN 2 2 && beqN w w) c (a (2, w)) = c
  rw [beqN_self w]; rfl

theorem upd2_other (a : Prod Nat Nat -> Bool) (w : Nat) (c : Bool) (v : Prod Nat Nat) (h : v.1 = 2 -> v.2 < w) :
    a v = upd2 a w c v := by
  show a v = cond (beqN v.1 2 && beqN v.2 w) c (a v)
  cases h1 : beqN v.1 2 with
  | false => rfl
  | true => rw [beqN_lt v.2 w (h (eq_beqN _ _ h1))]; rfl

theorem eq_sound (a : Prod Nat Nat -> Bool) (w : Nat) (l : Lit) (h : cnfT a (eqCl w l) = true) : a (2, w) = litT a l := by
  have h' : ((!a (2, w) || (litT a l || false)) && ((a (2, w) || (litT a (ng l) || false)) && true)) = true := h
  rw [lit_ng] at h'
  generalize a (2, w) = z at h'
  generalize litT a l = q at h'
  cases z <;> cases q <;> first | rfl | exact Bool.noConfusion h'

theorem eq_rev (a : Prod Nat Nat -> Bool) (w : Nat) (l : Lit) (h : a (2, w) = litT a l) : cnfT a (eqCl w l) = true := by
  show ((!a (2, w) || (litT a l || false)) && ((a (2, w) || (litT a (ng l) || false)) && true)) = true
  rw [lit_ng, h]
  cases litT a l <;> rfl

/-- **Soundness for circuits.** -/
theorem tsC_sound (a : Prod Nat Nat -> Bool) (h3 : a (3, 0) = false) :
    forall (C : Circ) (vs : List Bool) (k : Nat), (forall u, u < vs.length -> a (2, u) = rdW vs u) ->
      cnfT a (tsC C vs.length k) = true ->
      forall u, u < vs.length + C.length -> a (2, u) = rdW (accC (fun i => a (0, i)) vs C) u
  | [], vs, _, hw, _, u, hu => hw u hu
  | f :: C, vs, k, hw, h, u, hu => by
    have hs := band_t _ _ ((cnfT_app a _ _).symm.trans h)
    have hs2 := band_t _ _ ((cnfT_app a _ _).symm.trans hs.2)
    have e1 := ts_sound a h3 (clip vs.length f) k hs.1
    have e2 := eq_sound a vs.length _ hs2.1
    have ev := ev_clip (fun i => a (0, i)) vs (fun v => a (lv v)) (fun _ => rfl) hw f
    have hw' : forall u, u < (vs ++ [evV (rdV (fun i => a (0, i)) vs) f]).length ->
        a (2, u) = rdW (vs ++ [evV (rdV (fun i => a (0, i)) vs) f]) u := by
      intro u hu'
      rw [Found.Pnp650.len_app] at hu'
      cases Nat.lt_or_ge u vs.length with
      | inl r => rw [Found.Pnp679.nthW_app vs _ u r]; exact hw u r
      | inr r =>
        have e : u = vs.length := Nat.le_antisymm (Nat.le_of_lt_succ hu') r
        rw [e, rdW_last, e2, e1, ev]
    have hl : (vs ++ [evV (rdV (fun i => a (0, i)) vs) f]).length = vs.length + 1 := Found.Pnp650.len_app _ _
    have hC : cnfT a (tsC C (vs ++ [evV (rdV (fun i => a (0, i)) vs) f]).length (ts (clip vs.length f) k).2.2) = true := by
      rw [hl]; exact hs2.2
    have hu' : u < (vs ++ [evV (rdV (fun i => a (0, i)) vs) f]).length + C.length := by
      rw [hl, Nat.add_assoc, Nat.add_comm 1]; exact hu
    exact tsC_sound a h3 C _ _ hw' hC u hu'

/-- **Completeness for circuits.** -/
theorem tsC_comp : forall (C : Circ) (vs : List Bool) (k : Nat) (a : Prod Nat Nat -> Bool), a (3, 0) = false ->
    (forall u, u < vs.length -> a (2, u) = rdW vs u) ->
    Exists fun b : Prod Nat Nat -> Bool => (forall v, Vw k vs.length v -> a v = b v) /\
      cnfT b (tsC C vs.length k) = true
  | [], _, _, a, _, _ => ⟨a, fun _ _ => rfl, rfl⟩
  | f :: C, vs, k, a, h3, hw => by
    have ⟨b1, g1, c1, o1⟩ := ts_comp (clip vs.length f) k a h3
    have hv := ts_vw vs.length (clip vs.length f) k (wv_clip vs.length f)
    have k1 := ts_ge (clip vs.length f) k
    have ev := ev_clip (fun i => a (0, i)) vs (fun v => a (lv v)) (fun _ => rfl) hw f
    let c := evV (rdV (fun i => a (0, i)) vs) f
    let b2 := upd2 b1 vs.length c
    have g12 : forall v, Vw k vs.length v -> a v = b2 v := fun v hv' =>
      (g1 v hv'.1).trans (upd2_other b1 vs.length c v hv'.2)
    have g2 : forall v, Vw (ts (clip vs.length f) k).2.2 vs.length v -> b1 v = b2 v :=
      fun v hv' => upd2_other b1 vs.length c v hv'.2
    have h3' : b2 (3, 0) = false := (g12 (3, 0) (c_vw k vs.length)).symm.trans h3
    have hl : (vs ++ [c]).length = vs.length + 1 := Found.Pnp650.len_app _ _
    have hw2 : forall u, u < (vs ++ [c]).length -> b2 (2, u) = rdW (vs ++ [c]) u := by
      intro u hu
      rw [hl] at hu
      cases Nat.lt_or_ge u vs.length with
      | inl r =>
        rw [Found.Pnp679.nthW_app vs _ u r, ← hw u r]
        exact (g12 (2, u) ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun _ => r⟩).symm
      | inr r =>
        have e : u = vs.length := Nat.le_antisymm (Nat.le_of_lt_succ hu) r
        rw [e, rdW_last]; exact upd2_same b1 vs.length c
    have ⟨b3, g3, c3⟩ := tsC_comp C (vs ++ [c]) (ts (clip vs.length f) k).2.2 b2 h3' hw2
    have g3' : forall v, Vw (ts (clip vs.length f) k).2.2 (vs.length + 1) v -> b2 v = b3 v := by
      intro v hv'; apply g3 v; rw [hl]; exact hv'
    refine ⟨b3, fun v hv' => (g12 v hv').trans (g3' v (vw_mono k1 (Nat.le_succ _) v hv')), ?_⟩
    show cnfT b3 ((ts (clip vs.length f) k).1 ++ (eqCl vs.length (ts (clip vs.length f) k).2.1 ++
      tsC C (vs.length + 1) (ts (clip vs.length f) k).2.2)) = true
    rw [cnfT_app, cnfT_app]
    have ca : cnfT b3 (ts (clip vs.length f) k).1 = true := by
      rw [← cnfP_agree g3' _ (cnfP_mono (vw_mono (Nat.le_refl _) (Nat.le_succ _)) _ hv.1),
        ← cnfP_agree g2 _ hv.1]
      exact c1
    have cb : cnfT b3 (eqCl vs.length (ts (clip vs.length f) k).2.1) = true := by
      apply eq_rev
      have lv3 : litT b3 (ts (clip vs.length f) k).2.1 = litT b1 (ts (clip vs.length f) k).2.1 :=
        ((litP_agree g3' _ (vw_mono (Nat.le_refl _) (Nat.le_succ _) _ hv.2)).symm.trans
          (litP_agree g2 _ hv.2).symm)
      have w3 : b3 (2, vs.length) = b2 (2, vs.length) :=
        (g3' (2, vs.length) ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun _ => Nat.lt_succ_self _⟩).symm
      rw [w3, lv3, o1, ev]
      exact upd2_same b1 vs.length c
    have cc : cnfT b3 (tsC C (vs.length + 1) (ts (clip vs.length f) k).2.2) = true := by
      rw [← hl]; exact c3
    rw [ca, cb, cc]; rfl

end Found.Pnp2529

#print axioms Found.Pnp2529.wv_clip
#print axioms Found.Pnp2529.ev_clip
#print axioms Found.Pnp2529.vw_mono
#print axioms Found.Pnp2529.clP_mono
#print axioms Found.Pnp2529.cnfP_mono
#print axioms Found.Pnp2529.cnfP_app
#print axioms Found.Pnp2529.litP_agree
#print axioms Found.Pnp2529.clP_agree
#print axioms Found.Pnp2529.cnfP_agree
#print axioms Found.Pnp2529.lv_vw
#print axioms Found.Pnp2529.c_vw
#print axioms Found.Pnp2529.z_vw
#print axioms Found.Pnp2529.ts_vw
#print axioms Found.Pnp2529.upd2_same
#print axioms Found.Pnp2529.upd2_other
#print axioms Found.Pnp2529.eq_sound
#print axioms Found.Pnp2529.eq_rev
#print axioms Found.Pnp2529.tsC_sound
#print axioms Found.Pnp2529.tsC_comp
