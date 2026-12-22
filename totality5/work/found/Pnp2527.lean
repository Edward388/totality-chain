/-
  T330 piece 2527. found/Pnp2527 -- chain 6-7, RedPP step 1: the Tseitin translation of one formula into a CNF.
  RedPP (Pnp2525) asks that the NP language LA reduce non-uniformly to Sig3Lang. The route: the verifier of LA has
  polynomial circuits (Pnp757), a circuit becomes a CNF by Tseitin's translation, the input x enters through unit
  clauses only, and the CNF is a Sigma_3 instance with empty X and Y blocks (lib_shared acc/AccSig3Bin sat_sig3), so
  x maps to the instance by a projection (acc/AccBinCnf fill_cnf). This piece does one formula.
  Variables are pairs (tag, index) as in acc/AccCoEdCnf: tag 0 inputs, tag 2 circuit wires (lv), tag 1 Tseitin
  nodes numbered by a counter, (3, 0) the constant variable (forced false). ts f k returns the clauses, the literal
  that carries the value of f, and the next free counter. An and/or node z gets the three usual clauses.
    * soundness (ts_sound): every assignment with alpha (3, 0) = false that satisfies the clauses gives the output
      literal the value of f on the inputs read from alpha;
    * completeness (ts_comp): every assignment can be changed on the Tseitin nodes k, k+1, ... only so that the
      clauses hold, the output literal has the value of f, and nothing below k or outside tag 1 moves.
    * Lit, litT, clT, cnfT (acc/AccCoEdCnf), ng, lv, ts, cnfT_app, lit_ng, band_t, bool_and3, bool_or3, ts_sound,
      Below, CnfBelow, below_mono, lit_agree, cl_agree, cnf_agree, ts_ge, ts_below, beqN, beqN_self, beqN_lt, upd,
      upd_same, upd_other, ts_comp.
  CIC dependence: none.
-/
import lib.acc.AccSig3Bin
import found.Pnp314
namespace Found.Pnp2527
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open Found.Pnp314 (FmV evV)

/-- Negated literal. -/
def ng (l : Lit) : Lit := (!l.1, l.2)

/-- The CNF variable of a circuit variable: inputs (0, i), wires (2, w). -/
def lv : Sum Nat Nat -> Prod Nat Nat
  | .inl i => (0, i)
  | .inr w => (2, w)

/-- Tseitin translation of a formula with node counter k: clauses, output literal, next counter. -/
def ts : FmV (Sum Nat Nat) -> Nat -> Prod (List (List Lit)) (Prod Lit Nat)
  | .var v, k => ([], ((true, lv v), k))
  | .cst b, k => ([], ((!b, (3, 0)), k))
  | .neg f, k => ((ts f k).1, (ng (ts f k).2.1, (ts f k).2.2))
  | .and f g, k =>
    ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++
      [[(false, (1, (ts g (ts f k).2.2).2.2)), (ts f k).2.1],
       [(false, (1, (ts g (ts f k).2.2).2.2)), (ts g (ts f k).2.2).2.1],
       [(true, (1, (ts g (ts f k).2.2).2.2)), ng (ts f k).2.1, ng (ts g (ts f k).2.2).2.1]]),
     ((true, (1, (ts g (ts f k).2.2).2.2)), (ts g (ts f k).2.2).2.2 + 1))
  | .or f g, k =>
    ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++
      [[(true, (1, (ts g (ts f k).2.2).2.2)), ng (ts f k).2.1],
       [(true, (1, (ts g (ts f k).2.2).2.2)), ng (ts g (ts f k).2.2).2.1],
       [(false, (1, (ts g (ts f k).2.2).2.2)), (ts f k).2.1, (ts g (ts f k).2.2).2.1]]),
     ((true, (1, (ts g (ts f k).2.2).2.2)), (ts g (ts f k).2.2).2.2 + 1))

theorem cnfT_app (a : Prod Nat Nat -> Bool) : forall A B : List (List Lit), cnfT a (A ++ B) = (cnfT a A && cnfT a B)
  | [], _ => rfl
  | c :: A, B => by
    show (clT a c && cnfT a (A ++ B)) = ((clT a c && cnfT a A) && cnfT a B)
    rw [cnfT_app a A B]; cases clT a c <;> rfl

theorem lit_ng (a : Prod Nat Nat -> Bool) (l : Lit) : litT a (ng l) = !(litT a l) := by
  show cond (!l.1) (a l.2) (!a l.2) = !(cond l.1 (a l.2) (!a l.2))
  cases l.1 <;> cases a l.2 <;> rfl

theorem band_t : forall a b : Bool, (a && b) = true -> a = true /\ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem bool_and3 : forall z p q : Bool, ((!z || (p || false)) && ((!z || (q || false)) &&
    ((z || ((!p) || ((!q) || false))) && true))) = true -> z = (p && q)
  | true, true, true, _ => rfl
  | false, true, true, h => Bool.noConfusion h
  | true, false, _, h => Bool.noConfusion h
  | true, true, false, h => Bool.noConfusion h
  | false, false, _, _ => rfl
  | false, true, false, _ => rfl

theorem bool_or3 : forall z p q : Bool, ((z || ((!p) || false)) && ((z || ((!q) || false)) &&
    ((!z || (p || (q || false))) && true))) = true -> z = (p || q)
  | false, false, false, _ => rfl
  | true, false, false, h => Bool.noConfusion h
  | false, true, _, h => Bool.noConfusion h
  | false, false, true, h => Bool.noConfusion h
  | true, true, _, _ => rfl
  | true, false, true, _ => rfl

theorem and_cls (a : Prod Nat Nat -> Bool) (z : Prod Nat Nat) (p q : Lit)
    (h : cnfT a [[(false, z), p], [(false, z), q], [(true, z), ng p, ng q]] = true) : a z = (litT a p && litT a q) := by
  have h' : ((!a z || (litT a p || false)) && ((!a z || (litT a q || false)) &&
      ((a z || (litT a (ng p) || (litT a (ng q) || false))) && true))) = true := h
  rw [lit_ng, lit_ng] at h'
  exact bool_and3 _ _ _ h'

theorem or_cls (a : Prod Nat Nat -> Bool) (z : Prod Nat Nat) (p q : Lit)
    (h : cnfT a [[(true, z), ng p], [(true, z), ng q], [(false, z), p, q]] = true) : a z = (litT a p || litT a q) := by
  have h' : ((a z || (litT a (ng p) || false)) && ((a z || (litT a (ng q) || false)) &&
      ((!a z || (litT a p || (litT a q || false))) && true))) = true := h
  rw [lit_ng, lit_ng] at h'
  exact bool_or3 _ _ _ h'

/-- **Soundness**: satisfied clauses force the output literal to the value of the formula. -/
theorem ts_sound (a : Prod Nat Nat -> Bool) (h3 : a (3, 0) = false) :
    forall (f : FmV (Sum Nat Nat)) (k : Nat), cnfT a (ts f k).1 = true ->
      litT a (ts f k).2.1 = evV (fun v => a (lv v)) f
  | .var _, _, _ => rfl
  | .cst b, _, _ => by
    show cond (!b) (a (3, 0)) (!a (3, 0)) = b
    rw [h3]; cases b <;> rfl
  | .neg f, k, h => by
    show litT a (ng (ts f k).2.1) = !(evV (fun v => a (lv v)) f)
    rw [lit_ng, ts_sound a h3 f k h]
  | .and f g, k, h => by
    have hs := band_t _ _ ((cnfT_app a _ _).symm.trans h)
    have hs2 := band_t _ _ ((cnfT_app a _ _).symm.trans hs.2)
    have ef := ts_sound a h3 f k hs.1
    have eg := ts_sound a h3 g (ts f k).2.2 hs2.1
    have c3 := hs2.2
    show a (1, (ts g (ts f k).2.2).2.2) = (evV (fun v => a (lv v)) f && evV (fun v => a (lv v)) g)
    rw [← ef, ← eg]
    exact and_cls a _ _ _ c3
  | .or f g, k, h => by
    have hs := band_t _ _ ((cnfT_app a _ _).symm.trans h)
    have hs2 := band_t _ _ ((cnfT_app a _ _).symm.trans hs.2)
    have ef := ts_sound a h3 f k hs.1
    have eg := ts_sound a h3 g (ts f k).2.2 hs2.1
    have c3 := hs2.2
    show a (1, (ts g (ts f k).2.2).2.2) = (evV (fun v => a (lv v)) f || evV (fun v => a (lv v)) g)
    rw [← ef, ← eg]
    exact or_cls a _ _ _ c3

/-- v is not a Tseitin node, or a Tseitin node below k. -/
def Below (k : Nat) (v : Prod Nat Nat) : Prop := v.1 = 1 -> v.2 < k

def ClBelow (k : Nat) : List Lit -> Prop
  | [] => True
  | l :: c => Below k l.2 /\ ClBelow k c

def CnfBelow (k : Nat) : List (List Lit) -> Prop
  | [] => True
  | c :: f => ClBelow k c /\ CnfBelow k f

theorem below_mono {k k' : Nat} (h : k <= k') (v : Prod Nat Nat) (b : Below k v) : Below k' v :=
  fun e => Nat.lt_of_lt_of_le (b e) h

theorem cl_mono {k k' : Nat} (h : k <= k') : forall c : List Lit, ClBelow k c -> ClBelow k' c
  | [], _ => trivial
  | l :: c, hb => ⟨below_mono h l.2 hb.1, cl_mono h c hb.2⟩

theorem cnf_mono {k k' : Nat} (h : k <= k') : forall f : List (List Lit), CnfBelow k f -> CnfBelow k' f
  | [], _ => trivial
  | c :: f, hb => ⟨cl_mono h c hb.1, cnf_mono h f hb.2⟩

theorem cnfB_app (k : Nat) : forall A B : List (List Lit), CnfBelow k A -> CnfBelow k B -> CnfBelow k (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, cnfB_app k A B hA.2 hB⟩

/-- Two assignments agree off the Tseitin nodes and on the nodes below k. -/
def Agree (k : Nat) (a b : Prod Nat Nat -> Bool) : Prop := forall v, Below k v -> a v = b v

theorem agree_mono {k k' : Nat} (h : k <= k') (a b : Prod Nat Nat -> Bool) (g : Agree k' a b) : Agree k a b :=
  fun v hv => g v (below_mono h v hv)

theorem agree_trans {k : Nat} {a b c : Prod Nat Nat -> Bool} (g1 : Agree k a b) (g2 : Agree k b c) : Agree k a c :=
  fun v hv => (g1 v hv).trans (g2 v hv)

theorem lit_agree {k : Nat} {a b : Prod Nat Nat -> Bool} (g : Agree k a b) (l : Lit) (h : Below k l.2) :
    litT a l = litT b l := by
  show cond l.1 (a l.2) (!a l.2) = cond l.1 (b l.2) (!b l.2)
  rw [g l.2 h]

theorem cl_agree {k : Nat} {a b : Prod Nat Nat -> Bool} (g : Agree k a b) : forall c : List Lit, ClBelow k c ->
    clT a c = clT b c
  | [], _ => rfl
  | l :: c, h => by
    show (litT a l || clT a c) = (litT b l || clT b c)
    rw [lit_agree g l h.1, cl_agree g c h.2]

theorem cnf_agree {k : Nat} {a b : Prod Nat Nat -> Bool} (g : Agree k a b) : forall f : List (List Lit), CnfBelow k f ->
    cnfT a f = cnfT b f
  | [], _ => rfl
  | c :: f, h => by
    show (clT a c && cnfT a f) = (clT b c && cnfT b f)
    rw [cl_agree g c h.1, cnf_agree g f h.2]

theorem lv_below (k : Nat) : forall v : Sum Nat Nat, Below k (lv v)
  | .inl _ => fun e => Nat.noConfusion e
  | .inr _ => fun e => Nat.noConfusion (Nat.succ.inj e)

theorem c_below (k : Nat) : Below k (3, 0) := fun e => Nat.noConfusion (Nat.succ.inj e)

theorem ts_ge : forall (f : FmV (Sum Nat Nat)) (k : Nat), k <= (ts f k).2.2
  | .var _, k => Nat.le_refl k
  | .cst _, k => Nat.le_refl k
  | .neg f, k => ts_ge f k
  | .and f g, k => Nat.le_trans (ts_ge f k) (Nat.le_trans (ts_ge g (ts f k).2.2) (Nat.le_succ _))
  | .or f g, k => Nat.le_trans (ts_ge f k) (Nat.le_trans (ts_ge g (ts f k).2.2) (Nat.le_succ _))

theorem z_below (m : Nat) : Below (m + 1) (1, m) := fun _ => Nat.lt_succ_self m

theorem ng_below (k : Nat) (l : Lit) (h : Below k l.2) : Below k (ng l).2 := h

/-- All variables of the clauses and the output literal lie below the next counter. -/
theorem ts_below : forall (f : FmV (Sum Nat Nat)) (k : Nat),
    CnfBelow (ts f k).2.2 (ts f k).1 /\ Below (ts f k).2.2 (ts f k).2.1.2
  | .var v, k => ⟨trivial, lv_below k v⟩
  | .cst _, k => ⟨trivial, c_below k⟩
  | .neg f, k => ts_below f k
  | .and f g, k => by
    have hf := ts_below f k
    have hg := ts_below g (ts f k).2.2
    have m1 : (ts f k).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_trans (ts_ge g _) (Nat.le_succ _)
    have m2 : (ts g (ts f k).2.2).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_succ _
    have pf := below_mono m1 _ hf.2
    have pg := below_mono m2 _ hg.2
    have zb := z_below (ts g (ts f k).2.2).2.2
    refine ⟨cnfB_app _ _ _ (cnf_mono m1 _ hf.1) (cnfB_app _ _ _ (cnf_mono m2 _ hg.1) ?_), zb⟩
    exact ⟨⟨zb, pf, trivial⟩, ⟨zb, pg, trivial⟩, ⟨zb, pf, pg, trivial⟩, trivial⟩
  | .or f g, k => by
    have hf := ts_below f k
    have hg := ts_below g (ts f k).2.2
    have m1 : (ts f k).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_trans (ts_ge g _) (Nat.le_succ _)
    have m2 : (ts g (ts f k).2.2).2.2 <= (ts g (ts f k).2.2).2.2 + 1 := Nat.le_succ _
    have pf := below_mono m1 _ hf.2
    have pg := below_mono m2 _ hg.2
    have zb := z_below (ts g (ts f k).2.2).2.2
    refine ⟨cnfB_app _ _ _ (cnf_mono m1 _ hf.1) (cnfB_app _ _ _ (cnf_mono m2 _ hg.1) ?_), zb⟩
    exact ⟨⟨zb, pf, trivial⟩, ⟨zb, pg, trivial⟩, ⟨zb, pf, pg, trivial⟩, trivial⟩

def beqN : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beqN a b

theorem beqN_self : forall a : Nat, beqN a a = true
  | 0 => rfl
  | a + 1 => beqN_self a

theorem beqN_lt : forall a b : Nat, a < b -> beqN a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => beqN_lt a b (Nat.lt_of_succ_lt_succ h)

theorem eq_beqN : forall a b : Nat, beqN a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (eq_beqN a b h)

/-- Set the node variable (1, m) to c. -/
def upd (a : Prod Nat Nat -> Bool) (m : Nat) (c : Bool) (v : Prod Nat Nat) : Bool :=
  cond (beqN v.1 1 && beqN v.2 m) c (a v)

theorem upd_same (a : Prod Nat Nat -> Bool) (m : Nat) (c : Bool) : upd a m c (1, m) = c := by
  show cond (beqN 1 1 && beqN m m) c (a (1, m)) = c
  rw [beqN_self m]; rfl

theorem upd_other (a : Prod Nat Nat -> Bool) (m : Nat) (c : Bool) : Agree m a (upd a m c) := by
  intro v hv
  show a v = cond (beqN v.1 1 && beqN v.2 m) c (a v)
  cases h1 : beqN v.1 1 with
  | false => rfl
  | true => rw [beqN_lt v.2 m (hv (eq_beqN _ _ h1))]; rfl

theorem evV_cong (p q : Sum Nat Nat -> Bool) (h : forall v, p v = q v) : forall f : FmV (Sum Nat Nat), evV p f = evV q f
  | .var v => h v
  | .cst _ => rfl
  | .neg f => congrArg (fun b => !b) (evV_cong p q h f)
  | .and f g => by show (evV p f && evV p g) = (evV q f && evV q g); rw [evV_cong p q h f, evV_cong p q h g]
  | .or f g => by show (evV p f || evV p g) = (evV q f || evV q g); rw [evV_cong p q h f, evV_cong p q h g]

theorem and_rev (a : Prod Nat Nat -> Bool) (z : Prod Nat Nat) (p q : Lit) (h : a z = (litT a p && litT a q)) :
    cnfT a [[(false, z), p], [(false, z), q], [(true, z), ng p, ng q]] = true := by
  show ((!a z || (litT a p || false)) && ((!a z || (litT a q || false)) &&
      ((a z || (litT a (ng p) || (litT a (ng q) || false))) && true))) = true
  rw [lit_ng, lit_ng, h]
  cases litT a p <;> cases litT a q <;> rfl

theorem or_rev (a : Prod Nat Nat -> Bool) (z : Prod Nat Nat) (p q : Lit) (h : a z = (litT a p || litT a q)) :
    cnfT a [[(true, z), ng p], [(true, z), ng q], [(false, z), p, q]] = true := by
  show ((a z || (litT a (ng p) || false)) && ((a z || (litT a (ng q) || false)) &&
      ((!a z || (litT a p || (litT a q || false))) && true))) = true
  rw [lit_ng, lit_ng, h]
  cases litT a p <;> cases litT a q <;> rfl

/-- **Completeness**: the Tseitin nodes from k on can be set so that the clauses hold and the output literal carries
    the value of the formula. -/
theorem ts_comp : forall (f : FmV (Sum Nat Nat)) (k : Nat) (a : Prod Nat Nat -> Bool), a (3, 0) = false ->
    Exists fun b : Prod Nat Nat -> Bool => Agree k a b /\ cnfT b (ts f k).1 = true /\
      litT b (ts f k).2.1 = evV (fun v => a (lv v)) f
  | .var _, _, a, _ => ⟨a, fun _ _ => rfl, rfl, rfl⟩
  | .cst c, k, a, h3 => ⟨a, fun _ _ => rfl, rfl, by
      show cond (!c) (a (3, 0)) (!a (3, 0)) = c
      rw [h3]; cases c <;> rfl⟩
  | .neg f, k, a, h3 =>
    match ts_comp f k a h3 with
    | ⟨b, g, hc, ho⟩ => ⟨b, g, hc, by
        show litT b (ng (ts f k).2.1) = !(evV (fun v => a (lv v)) f)
        rw [lit_ng, ho]⟩
  | .and f g, k, a, h3 => by
    have ⟨b1, g1, c1, o1⟩ := ts_comp f k a h3
    have h3' : b1 (3, 0) = false := (g1 (3, 0) (c_below k)).symm.trans h3
    have ⟨b2, g2, c2, o2⟩ := ts_comp g (ts f k).2.2 b1 h3'
    have hf := ts_below f k
    have hg := ts_below g (ts f k).2.2
    have k1 := ts_ge f k
    have k2 := ts_ge g (ts f k).2.2
    have g3 := upd_other b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 && litT b2 (ts g (ts f k).2.2).2.1)
    have ef : litT b2 (ts f k).2.1 = litT b1 (ts f k).2.1 := (lit_agree g2 _ hf.2).symm
    have ev : evV (fun v => b1 (lv v)) g = evV (fun v => a (lv v)) g :=
      evV_cong _ _ (fun v => (g1 (lv v) (lv_below k v)).symm) g
    refine ⟨upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 && litT b2 (ts g (ts f k).2.2).2.1),
      agree_trans g1 (agree_trans (agree_mono k1 _ _ g2) (agree_mono (Nat.le_trans k1 k2) _ _ g3)), ?_, ?_⟩
    · show cnfT _ ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++ _)) = true
      rw [cnfT_app, cnfT_app]
      have cf : cnfT (upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 && litT b2 (ts g (ts f k).2.2).2.1))
          (ts f k).1 = true := by
        rw [← cnf_agree (agree_mono k2 _ _ g3) _ hf.1, ← cnf_agree g2 _ hf.1]; exact c1
      have cg : cnfT (upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 && litT b2 (ts g (ts f k).2.2).2.1))
          (ts g (ts f k).2.2).1 = true := by
        rw [← cnf_agree g3 _ hg.1]; exact c2
      rw [cf, cg]
      apply and_rev
      rw [upd_same, ← lit_agree g3 _ hg.2, ← lit_agree (agree_mono k2 _ _ g3) _ hf.2]
    · show upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 && litT b2 (ts g (ts f k).2.2).2.1)
          (1, (ts g (ts f k).2.2).2.2) = (evV (fun v => a (lv v)) f && evV (fun v => a (lv v)) g)
      rw [upd_same, ef, o1, o2, ev]
  | .or f g, k, a, h3 => by
    have ⟨b1, g1, c1, o1⟩ := ts_comp f k a h3
    have h3' : b1 (3, 0) = false := (g1 (3, 0) (c_below k)).symm.trans h3
    have ⟨b2, g2, c2, o2⟩ := ts_comp g (ts f k).2.2 b1 h3'
    have hf := ts_below f k
    have hg := ts_below g (ts f k).2.2
    have k1 := ts_ge f k
    have k2 := ts_ge g (ts f k).2.2
    have g3 := upd_other b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 || litT b2 (ts g (ts f k).2.2).2.1)
    have ef : litT b2 (ts f k).2.1 = litT b1 (ts f k).2.1 := (lit_agree g2 _ hf.2).symm
    have ev : evV (fun v => b1 (lv v)) g = evV (fun v => a (lv v)) g :=
      evV_cong _ _ (fun v => (g1 (lv v) (lv_below k v)).symm) g
    refine ⟨upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 || litT b2 (ts g (ts f k).2.2).2.1),
      agree_trans g1 (agree_trans (agree_mono k1 _ _ g2) (agree_mono (Nat.le_trans k1 k2) _ _ g3)), ?_, ?_⟩
    · show cnfT _ ((ts f k).1 ++ ((ts g (ts f k).2.2).1 ++ _)) = true
      rw [cnfT_app, cnfT_app]
      have cf : cnfT (upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 || litT b2 (ts g (ts f k).2.2).2.1))
          (ts f k).1 = true := by
        rw [← cnf_agree (agree_mono k2 _ _ g3) _ hf.1, ← cnf_agree g2 _ hf.1]; exact c1
      have cg : cnfT (upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 || litT b2 (ts g (ts f k).2.2).2.1))
          (ts g (ts f k).2.2).1 = true := by
        rw [← cnf_agree g3 _ hg.1]; exact c2
      rw [cf, cg]
      apply or_rev
      rw [upd_same, ← lit_agree g3 _ hg.2, ← lit_agree (agree_mono k2 _ _ g3) _ hf.2]
    · show upd b2 (ts g (ts f k).2.2).2.2 (litT b2 (ts f k).2.1 || litT b2 (ts g (ts f k).2.2).2.1)
          (1, (ts g (ts f k).2.2).2.2) = (evV (fun v => a (lv v)) f || evV (fun v => a (lv v)) g)
      rw [upd_same, ef, o1, o2, ev]

end Found.Pnp2527

#print axioms Found.Pnp2527.cnfT_app
#print axioms Found.Pnp2527.lit_ng
#print axioms Found.Pnp2527.band_t
#print axioms Found.Pnp2527.bool_and3
#print axioms Found.Pnp2527.bool_or3
#print axioms Found.Pnp2527.and_cls
#print axioms Found.Pnp2527.or_cls
#print axioms Found.Pnp2527.ts_sound
#print axioms Found.Pnp2527.below_mono
#print axioms Found.Pnp2527.cl_mono
#print axioms Found.Pnp2527.cnf_mono
#print axioms Found.Pnp2527.cnfB_app
#print axioms Found.Pnp2527.agree_mono
#print axioms Found.Pnp2527.agree_trans
#print axioms Found.Pnp2527.lit_agree
#print axioms Found.Pnp2527.cl_agree
#print axioms Found.Pnp2527.cnf_agree
#print axioms Found.Pnp2527.lv_below
#print axioms Found.Pnp2527.c_below
#print axioms Found.Pnp2527.ts_ge
#print axioms Found.Pnp2527.z_below
#print axioms Found.Pnp2527.ng_below
#print axioms Found.Pnp2527.ts_below
#print axioms Found.Pnp2527.beqN_self
#print axioms Found.Pnp2527.beqN_lt
#print axioms Found.Pnp2527.eq_beqN
#print axioms Found.Pnp2527.upd_same
#print axioms Found.Pnp2527.upd_other
#print axioms Found.Pnp2527.evV_cong
#print axioms Found.Pnp2527.and_rev
#print axioms Found.Pnp2527.or_rev
#print axioms Found.Pnp2527.ts_comp
