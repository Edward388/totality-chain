/-
  T330 piece 2318. found/Pnp2318 -- a counting circuit for a MOD gate (cell 3, ACC0 formulas as circuits 2).

  For m >= 1 a MOD_m gate over the child wires os is computed by layers of m wires each: layer 0 holds the one-hot
  residue of 0 (init0), and layer j + 1 holds the one-hot residue after the child j (gate: residue r stays when the
  child is false and comes from prv m r when it is true). A last wire negates the residue-0 wire. The residue moves
  by inc m (the wrap-around counter of Pnp2316/Pnp815) exactly when the child is true (step_res), every layer reads
  only earlier wires (Pnp2317.acc_flat), so after all layers the residue wires hold the left fold cB m 0 bs of the
  child values bs (lay_val) and the last wire holds its being nonzero (mod_val).
    * prv, vI, gate, init0, lay, endP, cB, ltAll, Chv, beq_congr, prv_lt, inc_lt, step_res, refB_gate, allR_gen,
      layer_val, chv_keep, lay_val, modC, mod_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2316
import found.Pnp2317

namespace Found.Pnp2318

set_option autoImplicit false

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC accC_app len_accC nth_evalC)
open Found.Pnp815 (wrapM)
open Found.Pnp2300 (beq_eq)
open Found.Pnp2281 (beq_self)
open Found.Pnp2303 (and_true_iff)
open Found.Pnp2310 (ltb lt_ltb)
open Found.Pnp2316 (inc)
open Found.Pnp2317 (refB allR mapE len_mapE acc_flat rdW_app_len genF len_genF rdW_gen nthW_app')
open Found.Owf140 (lenB_app)

def prv (m r : Nat) : Nat := match r with
  | 0 => Nat.pred m
  | r' + 1 => r'

def vI (w : Nat) : FmV (Sum Nat Nat) := .var (.inr w)

def gate (m p o r : Nat) : FmV (Sum Nat Nat) := .or (.and (vI (p + r)) (.neg (vI o))) (.and (vI (p + prv m r)) (vI o))

def init0 (r : Nat) : FmV (Sum Nat Nat) := .cst (Nat.beq 0 r)

def lay (m : Nat) : Nat -> List Nat -> Circ
  | _, [] => []
  | p, o :: os => genF (gate m p o) m ++ lay m (p + m) os

def endP (m : Nat) : Nat -> List Nat -> Nat
  | p, [] => p
  | p, _ :: os => endP m (p + m) os

def stepC (m : Nat) (c : Nat) : Bool -> Nat
  | true => inc m c
  | false => c

def cB (m : Nat) : Nat -> List Bool -> Nat
  | c, [] => c
  | c, b :: bs => cB m (stepC m c b) bs

def ltAll (p : Nat) : List Nat -> Prop
  | [] => True
  | o :: os => o < p /\ ltAll p os

def Chv (V : List Bool) : List Nat -> List Bool -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | o :: os, b :: bs => rdW V o = b /\ Chv V os bs

theorem beq_congr (a b a' b' : Nat) (h : Iff (a = b) (a' = b')) : Nat.beq a b = Nat.beq a' b' := by
  cases h1 : Nat.beq a b with
  | true => rw [h.mp (beq_eq a b h1), beq_self]
  | false =>
    cases h2 : Nat.beq a' b' with
    | false => rfl
    | true => rw [h.mpr (beq_eq a' b' h2), beq_self] at h1; cases h1

theorem prv_lt (m r : Nat) (hm : 0 < m) (hr : r < m) : prv m r < m := by
  cases r with
  | zero =>
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m => exact Nat.lt_succ_self m
  | succ r => exact Nat.lt_trans (Nat.lt_succ_self r) hr

theorem inc_lt (m c : Nat) (hc : c < m) : inc m c < m := by
  show wrapM m (c + 1) < m
  show (match Nat.beq (c + 1) m with | true => 0 | false => c + 1) < m
  cases h : Nat.beq (c + 1) m with
  | true => exact Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  | false =>
    cases Nat.lt_or_ge (c + 1) m with
    | inl hl => exact hl
    | inr hg =>
      have e : c + 1 = m := Nat.le_antisymm hc hg
      rw [e, beq_self] at h
      cases h

theorem stepC_lt (m c : Nat) (b : Bool) (hc : c < m) : stepC m c b < m := by
  cases b with
  | true => exact inc_lt m c hc
  | false => exact hc

theorem inc_iff (m c r : Nat) (hc : c < m) (hr : r < m) : Iff (c = prv m r) (inc m c = r) := by
  show Iff (c = prv m r) ((match Nat.beq (c + 1) m with | true => 0 | false => c + 1) = r)
  cases m with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ m =>
    cases h : Nat.beq (c + 1) (m + 1) with
    | true =>
      have e : c = m := Nat.succ.inj (beq_eq _ _ h)
      cases r with
      | zero => exact Iff.intro (fun _ => rfl) (fun _ => e)
      | succ r =>
        refine Iff.intro (fun h2 => ?_) (fun h2 => by cases h2)
        have e2 : c = r := h2
        rw [e] at e2
        rw [e2] at hr
        exact absurd hr (Nat.lt_irrefl _)
    | false =>
      cases r with
      | zero =>
        refine Iff.intro (fun h2 => ?_) (fun h2 => by cases h2)
        have e2 : c = m := h2
        rw [e2, beq_self] at h
        cases h
      | succ r => exact Iff.intro (fun h2 => by show c + 1 = r + 1; rw [show c = r from h2]) (fun h2 => Nat.succ.inj h2)

theorem step_res (m c r : Nat) (b : Bool) (hc : c < m) (hr : r < m) :
    ((Nat.beq c r && !b) || (Nat.beq c (prv m r) && b)) = Nat.beq (stepC m c b) r := by
  cases b with
  | false =>
    show ((Nat.beq c r && true) || (Nat.beq c (prv m r) && false)) = Nat.beq c r
    cases Nat.beq c r <;> cases Nat.beq c (prv m r) <;> rfl
  | true =>
    show ((Nat.beq c r && false) || (Nat.beq c (prv m r) && true)) = Nat.beq (inc m c) r
    rw [beq_congr c (prv m r) (inc m c) r (inc_iff m c r hc hr)]
    cases Nat.beq c r <;> cases Nat.beq (inc m c) r <;> rfl

theorem refB_gate (m p o r K : Nat) (hm : 0 < m) (hr : r < m) (hK : p + m <= K) (ho : o < K) :
    refB K (gate m p o r) = true := by
  have h1 : ltb (p + r) K = true := lt_ltb _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr p) hK)
  have h2 : ltb (p + prv m r) K = true :=
    lt_ltb _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (prv_lt m r hm hr) p) hK)
  have h3 : ltb o K = true := lt_ltb _ _ ho
  show ((ltb (p + r) K && ltb o K) && (ltb (p + prv m r) K && ltb o K)) = true
  rw [h1, h2, h3]
  rfl

theorem allR_gen (K : Nat) (f : Nat -> FmV (Sum Nat Nat)) : forall k : Nat, (forall r, r < k -> refB K (f r) = true) ->
    allR K (genF f k) = true
  | 0, _ => rfl
  | k + 1, h => by
    show allR K (genF f k ++ [f k]) = true
    have hk := allR_gen K f k (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self k)))
    exact allR_app K _ _ hk ((and_true_iff _ _).mpr (And.intro (h k (Nat.lt_succ_self k)) rfl))
where
  allR_app (K : Nat) : forall (A B : Circ), allR K A = true -> allR K B = true -> allR K (A ++ B) = true
    | [], _, _, hB => hB
    | g :: A, B, hA, hB => by
      have ⟨a1, a2⟩ := (and_true_iff _ _).mp hA
      exact (and_true_iff _ _).mpr (And.intro a1 (allR_app K A B a2 hB))

theorem layer_val (x : Nat -> Bool) (m p o c : Nat) (b : Bool) (V : List Bool) (hV : V.length = p + m) (hm : 0 < m)
    (hc : c < m) (hL : forall r, r < m -> rdW V (p + r) = Nat.beq c r) (ho : o < p + m) (hob : rdW V o = b) :
    (accC x V (genF (gate m p o) m)).length = (p + m) + m /\
    (forall r, r < m -> rdW (accC x V (genF (gate m p o) m)) ((p + m) + r) = Nat.beq (stepC m c b) r) /\
    (forall w, w < p + m -> rdW (accC x V (genF (gate m p o) m)) w = rdW V w) := by
  have hA : allR V.length (genF (gate m p o) m) = true := by
    rw [hV]
    exact allR_gen _ _ m (fun r hr => refB_gate m p o r (p + m) hm hr (Nat.le_refl _) ho)
  rw [acc_flat x _ V hA]
  refine And.intro ?_ (And.intro (fun r hr => ?_) (fun w hw => nthW_app' V _ w (by rw [hV]; exact hw)))
  · rw [lenB_app, len_mapE, len_genF, hV]
  · rw [<- hV, rdW_app_len, rdW_gen _ _ m r hr]
    show ((rdW V (p + r) && !(rdW V o)) || (rdW V (p + prv m r) && rdW V o)) = _
    rw [hL r hr, hL (prv m r) (prv_lt m r hm hr), hob]
    exact step_res m c r b hc hr

theorem ltAll_mono (p q : Nat) (h : p <= q) : forall os : List Nat, ltAll p os -> ltAll q os
  | [], _ => True.intro
  | _ :: os, ho => And.intro (Nat.lt_of_lt_of_le ho.1 h) (ltAll_mono p q h os ho.2)

theorem chv_keep (V V' : List Bool) (p : Nat) (hk : forall w, w < p -> rdW V' w = rdW V w) :
    forall (os : List Nat) (bs : List Bool), ltAll p os -> Chv V os bs -> Chv V' os bs
  | [], [], _, _ => True.intro
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | o :: os, _ :: bs, hl, h => And.intro ((hk o hl.1).trans h.1) (chv_keep V V' p hk os bs hl.2 h.2)

theorem lay_val (x : Nat -> Bool) (m : Nat) (hm : 0 < m) : forall (os : List Nat) (bs : List Bool) (p c : Nat)
    (V : List Bool), V.length = p + m -> c < m -> (forall r, r < m -> rdW V (p + r) = Nat.beq c r) ->
    ltAll (p + m) os -> Chv V os bs ->
    (accC x V (lay m p os)).length = endP m p os + m /\
    (forall r, r < m -> rdW (accC x V (lay m p os)) (endP m p os + r) = Nat.beq (cB m c bs) r)
  | [], [], p, c, V, hV, _, hL, _, _ => And.intro hV hL
  | [], _ :: _, _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, h => h.elim
  | o :: os, b :: bs, p, c, V, hV, hc, hL, hl, hch => by
    have ⟨l1, l2, l3⟩ := layer_val x m p o c b V hV hm hc hL hl.1 hch.1
    have ih := lay_val x m hm os bs (p + m) (stepC m c b) _ l1 (stepC_lt m c b hc) l2
      (ltAll_mono (p + m) (p + m + m) (Nat.le_add_right _ _) os hl.2)
      (chv_keep V _ (p + m) l3 os bs hl.2 hch.2)
    show (accC x V (genF (gate m p o) m ++ lay m (p + m) os)).length = endP m (p + m) os + m /\
      (forall r, r < m -> rdW (accC x V (genF (gate m p o) m ++ lay m (p + m) os)) (endP m (p + m) os + r) =
        Nat.beq (cB m (stepC m c b) bs) r)
    rw [accC_app]
    exact ih

/-- The MOD_m block over the child wires os, its wires starting at p0. -/
def modC (m p0 : Nat) (os : List Nat) : Circ :=
  genF init0 m ++ lay m p0 os ++ [.neg (vI (endP m p0 os))]

theorem mod_val (x : Nat -> Bool) (m p0 : Nat) (hm : 0 < m) (os : List Nat) (bs : List Bool) (vs : List Bool)
    (hv : vs.length = p0) (hl : ltAll p0 os) (hch : Chv vs os bs) :
    (accC x vs (modC m p0 os)).length = endP m p0 os + m + 1 /\
    rdW (accC x vs (modC m p0 os)) (endP m p0 os + m) = !(Nat.beq (cB m 0 bs) 0) := by
  have hA : allR vs.length (genF init0 m) = true := allR_gen _ _ m (fun _ _ => rfl)
  have hV0 : (accC x vs (genF init0 m)).length = p0 + m := by
    rw [acc_flat x _ vs hA, lenB_app, len_mapE, len_genF, hv]
  have hL0 : forall r, r < m -> rdW (accC x vs (genF init0 m)) (p0 + r) = Nat.beq 0 r := fun r hr => by
    rw [acc_flat x _ vs hA, <- hv, rdW_app_len, rdW_gen _ _ m r hr]
    rfl
  have hk0 : forall w, w < p0 -> rdW (accC x vs (genF init0 m)) w = rdW vs w := fun w hw =>
    nth_evalC x vs _ w (by rw [hv]; exact hw)
  have ⟨e1, e2⟩ := lay_val x m hm os bs p0 0 _ hV0 hm hL0 (ltAll_mono p0 (p0 + m) (Nat.le_add_right _ _) os hl)
    (chv_keep vs _ p0 hk0 os bs hl hch)
  have ap : accC x vs (modC m p0 os) =
      accC x (accC x (accC x vs (genF init0 m)) (lay m p0 os)) [.neg (vI (endP m p0 os))] := by
    show accC x vs ((genF init0 m ++ lay m p0 os) ++ [.neg (vI (endP m p0 os))]) = _
    rw [accC_app, accC_app]
  rw [ap]
  generalize accC x (accC x vs (genF init0 m)) (lay m p0 os) = W at e1 e2
  refine And.intro ?_ ?_
  · show (W ++ [evV (rdV x W) (.neg (vI (endP m p0 os)))]).length = _
    rw [lenB_app, e1]
    rfl
  · show rdW (W ++ [evV (rdV x W) (.neg (vI (endP m p0 os)))]) (endP m p0 os + m) = _
    rw [<- e1, show W.length = W.length + 0 from rfl, rdW_app_len]
    show (!(rdW W (endP m p0 os))) = _
    have e3 := e2 0 hm
    rw [Nat.add_zero] at e3
    rw [e3]

end Found.Pnp2318
#print axioms Found.Pnp2318.prv
#print axioms Found.Pnp2318.vI
#print axioms Found.Pnp2318.gate
#print axioms Found.Pnp2318.init0
#print axioms Found.Pnp2318.lay
#print axioms Found.Pnp2318.endP
#print axioms Found.Pnp2318.stepC
#print axioms Found.Pnp2318.cB
#print axioms Found.Pnp2318.ltAll
#print axioms Found.Pnp2318.Chv
#print axioms Found.Pnp2318.beq_congr
#print axioms Found.Pnp2318.prv_lt
#print axioms Found.Pnp2318.inc_lt
#print axioms Found.Pnp2318.stepC_lt
#print axioms Found.Pnp2318.inc_iff
#print axioms Found.Pnp2318.step_res
#print axioms Found.Pnp2318.refB_gate
#print axioms Found.Pnp2318.allR_gen
#print axioms Found.Pnp2318.layer_val
#print axioms Found.Pnp2318.ltAll_mono
#print axioms Found.Pnp2318.chv_keep
#print axioms Found.Pnp2318.lay_val
#print axioms Found.Pnp2318.modC
#print axioms Found.Pnp2318.mod_val
