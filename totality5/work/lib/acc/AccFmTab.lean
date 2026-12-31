/-
  lib/acc/AccFmTab.lean — T46 shared library, P vs NP cell 5' (round 1525, S5-b step 1). An ACC0 formula (AF of
  found.Pnp815: var, neg, andG, orG, modG) is laid out as a table of nodes in postorder (tbA, tbL); a node is a tag
  (0 var, 1 and, 2 or, 3 mod), a parameter (variable index or modulus) and its children, each a node index with a
  polarity bit, so negations cost no node. val x T t j: the value of node j after t rounds, every round applying each
  node's rule to the previous round's values (a variable node reads its input). tab_ok: after dpA f + 1 rounds the root
  reference of f carries evA x f; every child index is smaller than its node (WF) and later nodes never change earlier
  ones (val_ext). This is the round-by-round rule the layered circuit of S5-b computes.
    lit, allR, anyR, cntR, nodeV, val, ext, tbA, tbL, WF, Ext, val_ext, tab_ok, tabL_ok
  Lean 4 core only, hand proofs, no axioms.
-/
import found.Pnp815
import lib.ModN
namespace LibAccFmTab
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA cntM wrapM dpA dpL)

abbrev Node := Nat × Nat × List (Nat × Bool)
abbrev Tab := Nat × (Nat → Node)

def lit (v : Nat → Bool) (c : Nat × Bool) : Bool := cond c.2 (!(v c.1)) (v c.1)

def allR (v : Nat → Bool) : List (Nat × Bool) → Bool
  | [] => true
  | c :: l => lit v c && allR v l

def anyR (v : Nat → Bool) : List (Nat × Bool) → Bool
  | [] => false
  | c :: l => lit v c || anyR v l

def cntR (v : Nat → Bool) (m : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | c :: l => cond (lit v c) (wrapM m (cntR v m l + 1)) (cntR v m l)

def nzB : Nat → Bool
  | 0 => false
  | _ + 1 => true

def nodeV (x v : Nat → Bool) : Node → Bool
  | (0, i, _) => x i
  | (1, _, cs) => allR v cs
  | (2, _, cs) => anyR v cs
  | (_ + 3, m, cs) => nzB (cntR v m cs)

def val (x : Nat → Bool) (T : Tab) : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, j => nodeV x (val x T t) (T.2 j)

def ext (T : Tab) (n : Node) : Tab := (T.1 + 1, fun j => cond (Nat.beq j T.1) n (T.2 j))

mutual
def tbA : AF → Tab → Tab × (Nat × Bool)
  | .var i, T => (ext T (0, i, []), (T.1, false))
  | .neg f, T => ((tbA f T).1, ((tbA f T).2.1, !(tbA f T).2.2))
  | .andG l, T => (ext (tbL l T).1 (1, 0, (tbL l T).2), ((tbL l T).1.1, false))
  | .orG l, T => (ext (tbL l T).1 (2, 0, (tbL l T).2), ((tbL l T).1.1, false))
  | .modG m l, T => (ext (tbL l T).1 (3, m, (tbL l T).2), ((tbL l T).1.1, false))
def tbL : AFL → Tab → Tab × List (Nat × Bool)
  | .nil, T => (T, [])
  | .cons f l, T => ((tbL l (tbA f T).1).1, (tbA f T).2 :: (tbL l (tbA f T).1).2)
end

/-- every element satisfies P. -/
def allL (P : Nat × Bool → Prop) : List (Nat × Bool) → Prop
  | [] => True
  | c :: l => P c ∧ allL P l

theorem allL_mono (P Q : Nat × Bool → Prop) (h : ∀ c, P c → Q c) : ∀ l, allL P l → allL Q l
  | [], _ => True.intro
  | c :: l, hl => ⟨h c hl.1, allL_mono P Q h l hl.2⟩

/-- children of node j have smaller indices. -/
def WF (T : Tab) : Prop := ∀ j, j < T.1 → allL (fun c => c.1 < j) (T.2 j).2.2

def Ext (T T' : Tab) : Prop := T.1 ≤ T'.1 ∧ ∀ j, j < T.1 → T'.2 j = T.2 j

theorem ext_refl (T : Tab) : Ext T T := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ext_trans (A B C : Tab) (h1 : Ext A B) (h2 : Ext B C) : Ext A C :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj => by rw [h2.2 j (Nat.lt_of_lt_of_le hj h1.1), h1.2 j hj]⟩

theorem beq_lt {j n : Nat} (h : j < n) : Nat.beq j n = false := by
  cases e : Nat.beq j n with
  | false => rfl
  | true => rw [LibMod.beq_true e] at h; exact absurd h (Nat.lt_irrefl n)

theorem ext_ext (T : Tab) (n : Node) : Ext T (ext T n) :=
  ⟨Nat.le_succ _, fun j hj => by show cond (Nat.beq j T.1) n (T.2 j) = T.2 j; rw [beq_lt hj]; rfl⟩

theorem ext_top (T : Tab) (n : Node) : (ext T n).2 T.1 = n := by
  show cond (Nat.beq T.1 T.1) n (T.2 T.1) = n; rw [LibMod.beq_self]; rfl

theorem wf_ext (T : Tab) (n : Node) (hw : WF T) (hn : allL (fun c => c.1 < T.1) n.2.2) : WF (ext T n) := by
  intro j hj
  cases e : Nat.beq j T.1 with
  | true =>
    have jt : j = T.1 := LibMod.beq_true e
    show allL (fun c => c.1 < j) (cond (Nat.beq j T.1) n (T.2 j)).2.2
    rw [e]; rw [jt]; exact hn
  | false =>
    have hj2 : j < T.1 := by
      cases Nat.lt_or_ge j T.1 with
      | inl l => exact l
      | inr g =>
        have : j = T.1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
        rw [this, LibMod.beq_self] at e; exact nomatch e
    show allL (fun c => c.1 < j) (cond (Nat.beq j T.1) n (T.2 j)).2.2
    rw [e]; exact hw j hj2

theorem lit_congr (v v' : Nat → Bool) (c : Nat × Bool) (h : v c.1 = v' c.1) : lit v c = lit v' c := by
  show cond c.2 (!(v c.1)) (v c.1) = cond c.2 (!(v' c.1)) (v' c.1); rw [h]

theorem allR_congr (v v' : Nat → Bool) : ∀ l, allL (fun c => v c.1 = v' c.1) l → allR v l = allR v' l
  | [], _ => rfl
  | c :: l, h => by
    show (lit v c && allR v l) = (lit v' c && allR v' l)
    rw [lit_congr v v' c h.1, allR_congr v v' l h.2]

theorem anyR_congr (v v' : Nat → Bool) : ∀ l, allL (fun c => v c.1 = v' c.1) l → anyR v l = anyR v' l
  | [], _ => rfl
  | c :: l, h => by
    show (lit v c || anyR v l) = (lit v' c || anyR v' l)
    rw [lit_congr v v' c h.1, anyR_congr v v' l h.2]

theorem cntR_congr (v v' : Nat → Bool) (m : Nat) : ∀ l, allL (fun c => v c.1 = v' c.1) l → cntR v m l = cntR v' m l
  | [], _ => rfl
  | c :: l, h => by
    show cond (lit v c) (wrapM m (cntR v m l + 1)) (cntR v m l) = cond (lit v' c) (wrapM m (cntR v' m l + 1)) (cntR v' m l)
    rw [lit_congr v v' c h.1, cntR_congr v v' m l h.2]

theorem nodeV_congr (x v v' : Nat → Bool) : ∀ (n : Node), allL (fun c => v c.1 = v' c.1) n.2.2 → nodeV x v n = nodeV x v' n
  | (0, _, _), _ => rfl
  | (1, _, cs), h => allR_congr v v' cs h
  | (2, _, cs), h => anyR_congr v v' cs h
  | (_ + 3, m, cs), h => by show nzB (cntR v m cs) = nzB (cntR v' m cs); rw [cntR_congr v v' m cs h]

/-- **val_ext.** Extending a well-formed table does not change the values of its nodes. -/
theorem val_ext (x : Nat → Bool) (T T' : Tab) (hw : WF T) (he : Ext T T') : ∀ t j, j < T.1 → val x T' t j = val x T t j
  | 0, _, _ => rfl
  | t + 1, j, hj => by
    show nodeV x (val x T' t) (T'.2 j) = nodeV x (val x T t) (T.2 j)
    rw [he.2 j hj]
    exact nodeV_congr x _ _ (T.2 j) (allL_mono _ _ (fun c hc => val_ext x T T' hw he t c.1
      (Nat.lt_trans hc hj)) _ (hw j hj))

theorem lit_neg (v : Nat → Bool) (j : Nat) (p : Bool) : lit v (j, !p) = !(lit v (j, p)) := by
  show cond (!p) (!(v j)) (v j) = !(cond p (!(v j)) (v j))
  cases p <;> cases v j <;> rfl

theorem le_max_l (a b : Nat) : a ≤ Nat.max a b := by
  show a ≤ (@ite _ (a ≤ b) (Nat.decLe a b) b a)
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl a
theorem le_max_r (a b : Nat) : b ≤ Nat.max a b := by
  show b ≤ (@ite _ (a ≤ b) (Nat.decLe a b) b a)
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse h => exact Nat.le_of_lt (Nat.lt_of_not_le h)


/-- an and/or/mod node over children refs rs of a well-formed table T1 (all refs below T1.1). -/
theorem node_core (k m : Nat) (T T1 : Tab) (rs : List (Nat × Bool)) (hw1 : WF T1) (he : Ext T T1)
    (hb : allL (fun c => c.1 < T1.1) rs) :
    WF (ext T1 (k, m, rs)) ∧ Ext T (ext T1 (k, m, rs)) ∧ T1.1 < (ext T1 (k, m, rs)).1 ∧
    ∀ (x : Nat → Bool) (t : Nat), lit (val x (ext T1 (k, m, rs)) (t + 1)) (T1.1, false) = nodeV x (val x T1 t) (k, m, rs) := by
  refine ⟨wf_ext T1 _ hw1 hb, ext_trans _ _ _ he (ext_ext T1 _), Nat.lt_succ_self _, fun x t => ?_⟩
  show nodeV x (val x (ext T1 (k, m, rs)) t) ((ext T1 (k, m, rs)).2 T1.1) = nodeV x (val x T1 t) (k, m, rs)
  rw [ext_top]
  exact nodeV_congr x _ _ (k, m, rs) (allL_mono _ _ (fun c hc => val_ext x T1 _ hw1 (ext_ext T1 _) t c.1 hc) rs hb)

mutual
/-- **tab_ok.** The table of f extends T, stays well formed, and its root reference carries evA x f from round
    dpA f + 1 on. -/
theorem tab_ok : ∀ (f : AF) (T : Tab), WF T → WF (tbA f T).1 ∧ Ext T (tbA f T).1 ∧ (tbA f T).2.1 < (tbA f T).1.1 ∧
    ∀ (x : Nat → Bool) (t : Nat), dpA f + 1 ≤ t → lit (val x (tbA f T).1 t) (tbA f T).2 = evA x f
  | .var i, T, hw => ⟨wf_ext T _ hw True.intro, ext_ext T _, Nat.lt_succ_self _, fun x t ht => by
      match t, ht with
      | t' + 1, _ =>
        show cond false _ (nodeV x (val x (ext T (0, i, [])) t') ((ext T (0, i, [])).2 T.1)) = x i
        rw [ext_top]; rfl⟩
  | .neg f, T, hw =>
    match tab_ok f T hw with
    | ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x t ht => by
        show lit (val x (tbA f T).1 t) ((tbA f T).2.1, !(tbA f T).2.2) = !(evA x f)
        rw [lit_neg, ← h4 x t ht]⟩
  | .andG l, T, hw =>
    match tabL_ok l T hw with
    | ⟨h1, h2, h3, h4⟩ =>
    match node_core 1 0 T (tbL l T).1 (tbL l T).2 h1 h2 h3 with
    | ⟨n1, n2, n3, n4⟩ => ⟨n1, n2, n3, fun x t ht => by
        match t, ht with
        | t' + 1, ht' =>
          show lit (val x (ext (tbL l T).1 (1, 0, (tbL l T).2)) (t' + 1)) ((tbL l T).1.1, false) = _
          rw [n4 x t']
          exact (h4 x t' (Nat.le_of_succ_le_succ ht')).1⟩
  | .orG l, T, hw =>
    match tabL_ok l T hw with
    | ⟨h1, h2, h3, h4⟩ =>
    match node_core 2 0 T (tbL l T).1 (tbL l T).2 h1 h2 h3 with
    | ⟨n1, n2, n3, n4⟩ => ⟨n1, n2, n3, fun x t ht => by
        match t, ht with
        | t' + 1, ht' =>
          show lit (val x (ext (tbL l T).1 (2, 0, (tbL l T).2)) (t' + 1)) ((tbL l T).1.1, false) = _
          rw [n4 x t']
          exact (h4 x t' (Nat.le_of_succ_le_succ ht')).2.1⟩
  | .modG m l, T, hw =>
    match tabL_ok l T hw with
    | ⟨h1, h2, h3, h4⟩ =>
    match node_core 3 m T (tbL l T).1 (tbL l T).2 h1 h2 h3 with
    | ⟨n1, n2, n3, n4⟩ => ⟨n1, n2, n3, fun x t ht => by
        match t, ht with
        | t' + 1, ht' =>
          show lit (val x (ext (tbL l T).1 (3, m, (tbL l T).2)) (t' + 1)) ((tbL l T).1.1, false) = _
          rw [n4 x t']
          show nzB (cntR _ m _) = _
          rw [(h4 x t' (Nat.le_of_succ_le_succ ht')).2.2 m]
          show _ = (match cntM x m l with
            | 0 => false
            | _ + 1 => true)
          cases cntM x m l <;> rfl⟩
theorem tabL_ok : ∀ (l : AFL) (T : Tab), WF T → WF (tbL l T).1 ∧ Ext T (tbL l T).1 ∧
    allL (fun c => c.1 < (tbL l T).1.1) (tbL l T).2 ∧
    ∀ (x : Nat → Bool) (t : Nat), dpL l + 1 ≤ t → allR (val x (tbL l T).1 t) (tbL l T).2 = allA x l ∧
      anyR (val x (tbL l T).1 t) (tbL l T).2 = anyA x l ∧
      ∀ m, cntR (val x (tbL l T).1 t) m (tbL l T).2 = cntM x m l
  | .nil, T, hw => ⟨hw, ext_refl T, True.intro, fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | .cons f l, T, hw =>
    match tab_ok f T hw with
    | ⟨a1, a2, a3, a4⟩ =>
    match tabL_ok l (tbA f T).1 a1 with
    | ⟨b1, b2, b3, b4⟩ => ⟨b1, ext_trans _ _ _ a2 b2,
        ⟨Nat.lt_of_lt_of_le a3 b2.1, b3⟩, fun x t ht => by
          have hf : lit (val x (tbL l (tbA f T).1).1 t) (tbA f T).2 = evA x f := by
            rw [← a4 x t (Nat.le_trans (Nat.succ_le_succ (le_max_l _ _)) ht)]
            exact lit_congr _ _ _ (val_ext x _ _ a1 b2 t _ a3)
          have hl := b4 x t (Nat.le_trans (Nat.succ_le_succ (le_max_r _ _)) ht)
          refine ⟨?_, ?_, fun m => ?_⟩
          · show (lit (val x (tbL l (tbA f T).1).1 t) (tbA f T).2 && allR (val x (tbL l (tbA f T).1).1 t) (tbL l (tbA f T).1).2) = (evA x f && allA x l)
            rw [hf, hl.1]
          · show (lit (val x (tbL l (tbA f T).1).1 t) (tbA f T).2 || anyR (val x (tbL l (tbA f T).1).1 t) (tbL l (tbA f T).1).2) = (evA x f || anyA x l)
            rw [hf, hl.2.1]
          · show cond (lit (val x (tbL l (tbA f T).1).1 t) (tbA f T).2) (wrapM m (cntR (val x (tbL l (tbA f T).1).1 t) m (tbL l (tbA f T).1).2 + 1)) (cntR (val x (tbL l (tbA f T).1).1 t) m (tbL l (tbA f T).1).2)
              = cntM x m (.cons f l)
            rw [hf, hl.2.2 m]
            show _ = (match evA x f with
              | true => wrapM m (cntM x m l + 1)
              | false => cntM x m l)
            cases evA x f <;> rfl⟩
end

end LibAccFmTab

#print axioms LibAccFmTab.allL_mono
#print axioms LibAccFmTab.ext_refl
#print axioms LibAccFmTab.ext_trans
#print axioms LibAccFmTab.beq_lt
#print axioms LibAccFmTab.ext_ext
#print axioms LibAccFmTab.ext_top
#print axioms LibAccFmTab.wf_ext
#print axioms LibAccFmTab.lit_congr
#print axioms LibAccFmTab.allR_congr
#print axioms LibAccFmTab.anyR_congr
#print axioms LibAccFmTab.cntR_congr
#print axioms LibAccFmTab.nodeV_congr
#print axioms LibAccFmTab.val_ext
#print axioms LibAccFmTab.lit_neg
#print axioms LibAccFmTab.le_max_l
#print axioms LibAccFmTab.le_max_r
#print axioms LibAccFmTab.node_core
#print axioms LibAccFmTab.tab_ok
#print axioms LibAccFmTab.tabL_ok
