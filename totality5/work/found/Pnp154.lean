/-
  T330 piece 154. found/Pnp154 -- the counting form of the matching switching lemma
  (proof complexity ladder, step 3: bounded-depth Frege).

  badB N s F rho: the canonical tree of the restricted DNF has a branch of length at least s.
  With l + m = N, terms of F that are matchings of length at most w inside the board:
      #{rho with l pairs, bad}
        <= sum over k <= m of cntR N (l + k) * [s <= 2k] * |codeM w s| * |codeA K s|,
  K = w + w + (m + 1 + m) (switch_count). Each bad rho is charged to (k, g, masks, ans) from
  hyb_code (bad_wit); for fixed (k, g, masks, ans) at most one rho decodes (uniq, by
  seq_eq_of_pairs and agree_le1). Tools: msz_le (an injective restriction has at most N pairs),
  fv_bound, eqS, swap_le, tm_sum, per_k.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp153

namespace Found.Pnp154

open Found.Pnp65 (bv cntI)
open Found.Pnp90 (allI allI_of)
open Found.Pnp99 (cntI_le_k)
open Found.Pnp115 (lsum beq_eq beq_self anyL lsum_le lsum_zero_of one_mul')
open Found.Pnp116 (anyL_ex)
open Found.Pnp118 (ble_le le_ble)
open Found.Pnp120 (mapL)
open Found.Pnp122 (lsum_swap anyL_false_all)
open Found.Pnp123 (Dist)
open Found.Pnp124 (allSeq rng mem_rng mem_rng_of rng_dist len_mapL lsum_const_eq lsum_mul_r)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp126 (pigeon)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp133 (Compat)
open Found.Pnp136 (brs)
open Found.Pnp141 (filt mem_filt dist_filt ct subB)
open Found.Pnp142 (and_l and_r subB_mem)
open Found.Pnp143 (tp agree_le1 seq_eq_of_pairs)
open Found.Pnp144 (mB msz inR injB_inj len_filt_rng dist_mapL)
open Found.Pnp145 (cntR bv_and lsum_congr)
open Found.Pnp146 (rmap dec)
open Found.Pnp149 (subB_true add_cancel_l ex_add)
open Found.Pnp151 (codeM codeA masks_mem ans_mem lsum_ge_mem lsum_witness)
open Found.Pnp152 (FVof len_FVof)
open Found.Pnp153 (PgU HlU hyb_code)

/-- An injective restriction has at most N pairs. -/
theorem msz_le (N L : Nat) (g : Nat -> Nat) (h : inR N L g = true) : L <= N := by
  have hl : msz N g = L := beq_eq _ _ (and_r h)
  have hinj := injB_inj N g (and_l h)
  have dL : Dist (filt (mB N g) (rng (N + 1))) := dist_filt _ _ (rng_dist (N + 1))
  have T_len : (mapL g (filt (mB N g) (rng (N + 1)))).length = L := by
    rw [len_mapL, len_filt_rng]
    exact hl
  have T_dist : Dist (mapL g (filt (mB N g) (rng (N + 1)))) := dist_mapL g _ dL (fun a b ha hb e =>
    hinj a b (mem_rng _ _ (mem_filt _ a _ ha).1) (mem_rng _ _ (mem_filt _ b _ hb).1)
      (lt_of_blt _ _ (mem_filt _ a _ ha).2) e)
  have used : L <= cntI (fun _ => true) N := by
    rw [<- T_len]
    refine pigeon _ N _ T_dist (fun v hv => ?_)
    have ⟨a, ha⟩ := mem_mapL_inv g v _ hv
    have fa := mem_filt _ a _ ha.1
    refine And.intro ?_ rfl
    rw [ha.2]
    exact lt_of_blt _ _ fa.2
  exact Nat.le_trans used (cntI_le_k _ N)

theorem fv_bound (N l m k : Nat) (hlm : l + m = N) (g : Nat -> Nat) (h : inR N (l + k) g = true) :
    k <= m /\ (FVof N g).length <= m + 1 + m := by
  have hk : l + k <= l + m := by
    rw [hlm]
    exact msz_le N (l + k) g h
  have km : k <= m := add_cancel_l l k m hk
  have ⟨m', hm'⟩ := ex_add k m km
  have e : (l + k) + m' = N := by
    rw [<- hlm, hm', Nat.add_comm m' k, Nat.add_assoc]
  have b := len_FVof N (l + k) m' e g h
  refine And.intro km (Nat.le_trans b ?_)
  have mm : m' <= m := by
    rw [hm']
    exact Nat.le_add_right m' k
  exact Nat.add_le_add (Nat.add_le_add_right mm 1) mm

/-! Set equality of pair lists and uniqueness of the decoded restriction. -/

def eqS (a b : List (Nat × Nat)) : Bool := subB a b && subB b a

theorem eqS_sub (a b : List (Nat × Nat)) (h : eqS a b = true) :
    (forall x, x ∈ a -> x ∈ b) /\ (forall x, x ∈ b -> x ∈ a) :=
  And.intro (subB_mem a b (and_l h)) (subB_mem b a (and_r h))

theorem eqS_of (a b : List (Nat × Nat)) (h1 : forall x, x ∈ a -> x ∈ b) (h2 : forall x, x ∈ b -> x ∈ a) :
    eqS a b = true := by
  show (subB a b && subB b a) = true
  rw [subB_true b a h1, subB_true a b h2]
  try rfl

theorem uniq (N : Nat) (L : List (Nat × Nat)) :
    lsum (fun rho => bv (eqS (tp N rho (N + 1)) L)) (allSeq (N + 1) (N + 1)) <= 1 := by
  cases e : anyL (fun rho => eqS (tp N rho (N + 1)) L) (allSeq (N + 1) (N + 1)) with
  | false =>
    have z : lsum (fun rho => bv (eqS (tp N rho (N + 1)) L)) (allSeq (N + 1) (N + 1)) = 0 :=
      lsum_zero_of (fun rho => bv (eqS (tp N rho (N + 1)) L)) (allSeq (N + 1) (N + 1)) (fun rho hr => by
        have t : eqS (tp N rho (N + 1)) L = false := anyL_false_all _ _ e rho hr
        show bv (eqS (tp N rho (N + 1)) L) = 0
        rw [t]
        try rfl)
    rw [z]
    exact Nat.zero_le 1
  | true =>
    have ⟨r0, hr0⟩ := anyL_ex _ _ e
    have s0 := eqS_sub _ _ hr0.2
    refine Nat.le_trans (lsum_le _ (fun f => bv (allI (fun i => Nat.beq (f i) (r0 i)) (N + 1))) _ (fun rho hr => ?_))
      (agree_le1 (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) r0 (N + 1))
    show bv (eqS (tp N rho (N + 1)) L) <= bv (allI (fun i => Nat.beq (rho i) (r0 i)) (N + 1))
    cases e2 : eqS (tp N rho (N + 1)) L with
    | false => exact Nat.zero_le _
    | true =>
      have s1 := eqS_sub _ _ e2
      have ag := seq_eq_of_pairs N rho r0 hr hr0.1 (fun x hx => s0.2 x (s1.1 x hx)) (fun x hx => s1.2 x (s0.1 x hx))
      have ai : allI (fun i => Nat.beq (rho i) (r0 i)) (N + 1) = true := allI_of _ (N + 1) (fun i hi => by
        show Nat.beq (rho i) (r0 i) = true
        rw [ag i hi]
        exact beq_self _)
      exact Nat.le_of_eq (congrArg bv ai).symm

/-! The charge. -/

def badB (N s : Nat) (F : List (List (Nat × Nat))) (rho : Nat -> Nat) : Bool :=
  anyL (fun x : List (Nat × Nat) × Bool => Nat.ble s x.1.length)
    (brs (ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) []))

def Dc (N s : Nat) (F : List (List (Nat × Nat))) (g : Nat -> Nat) (mk : List (List Nat)) (a : List Nat) :
    List (Nat × Nat) := dec F (FVof N g) mk (tp N g (N + 1)) [] a s

def cg (N l s k : Nat) (g : Nat -> Nat) : Bool := inR N (l + k) g && Nat.ble s (k + k)

def Tm (N l s : Nat) (F : List (List (Nat × Nat))) (rho : Nat -> Nat) (k : Nat) (g : Nat -> Nat)
    (mk : List (List Nat)) (a : List Nat) : Nat :=
  bv (cg N l s k g && eqS (tp N rho (N + 1)) (Dc N s F g mk a))

theorem bad_wit (N l m w s : Nat) (hlm : l + m = N) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Found.Pnp115.Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inR N l rho && badB N s F rho)) (allSeq (N + 1) (N + 1)) <=
    lsum (fun rho => lsum (fun k => lsum (fun g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1))) (rng (m + 1))) (allSeq (N + 1) (N + 1)) :=
  lsum_witness (fun rho => inR N l rho && badB N s F rho)
    (fun rho k => lsum (fun g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)))
    (allSeq (N + 1) (N + 1)) (rng (m + 1)) (fun rho hr hb => by
      have hR : inR N l rho = true := and_l hb
      have hbad : badB N s F rho = true := and_r hb
      have ⟨x, hx⟩ := anyL_ex _ _ hbad
      have hs : s <= x.1.length := ble_le _ _ hx.2
      have ⟨k, g, hgA, hgR, hsk, masks, ans, hml, hmk, hl, hab, hd1, hd2⟩ :=
        hyb_code N l w s F hFt hFr rho hr hR x hx.1 hs
      have fb := fv_bound N l m k hlm g hgR
      have hA : ans ∈ codeA (w + w + (m + 1 + m)) s :=
        ans_mem _ s ans hl (fun a ha => Nat.lt_of_lt_of_le (hab a ha) (Nat.add_le_add_left fb.2 (w + w)))
      have hM : masks ∈ codeM w s := masks_mem w s masks hml hmk
      have ec : (cg N l s k g && eqS (tp N rho (N + 1)) (Dc N s F g masks ans)) = true := by
        show ((inR N (l + k) g && Nat.ble s (k + k)) && eqS (tp N rho (N + 1)) (Dc N s F g masks ans)) = true
        rw [hgR, le_ble s (k + k) hsk, eqS_of (tp N rho (N + 1)) (Dc N s F g masks ans) hd2 hd1]
        try rfl
      have t1 : 1 <= Tm N l s F rho k g masks ans := Nat.le_of_eq (congrArg bv ec).symm
      have t2 := lsum_ge_mem (fun a => Tm N l s F rho k g masks a) (codeA (w + w + (m + 1 + m)) s) ans hA
      have t3 := lsum_ge_mem (fun mk => lsum (fun a => Tm N l s F rho k g mk a) (codeA (w + w + (m + 1 + m)) s))
        (codeM w s) masks hM
      have t4 := lsum_ge_mem (fun g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a)
        (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)) g hgA
      exact Exists.intro k (And.intro (mem_rng_of (m + 1) k (Nat.lt_succ_of_le fb.1))
        (Nat.le_trans t1 (Nat.le_trans t2 (Nat.le_trans t3 t4)))))

/-! Summing the charges. -/

theorem swap_le {α β : Type} (f : α -> β -> Nat) (A : List α) (B : List β) (c : β -> Nat)
    (h : forall b, b ∈ B -> lsum (fun a => f a b) A <= c b) :
    lsum (fun a => lsum (fun b => f a b) B) A <= lsum c B :=
  Nat.le_trans (Nat.le_of_eq (lsum_swap f B A)) (lsum_le _ c B h)

theorem tm_sum (N l s : Nat) (F : List (List (Nat × Nat))) (k : Nat) (g : Nat -> Nat) (mk : List (List Nat))
    (a : List Nat) : lsum (fun rho => Tm N l s F rho k g mk a) (allSeq (N + 1) (N + 1)) <= bv (cg N l s k g) := by
  have e : lsum (fun rho => Tm N l s F rho k g mk a) (allSeq (N + 1) (N + 1)) =
      lsum (fun rho => bv (eqS (tp N rho (N + 1)) (Dc N s F g mk a)) * bv (cg N l s k g)) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun rho _ =>
      (bv_and (cg N l s k g) (eqS (tp N rho (N + 1)) (Dc N s F g mk a))).trans (Nat.mul_comm _ _))
  rw [e, lsum_mul_r]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (uniq N _)) (Nat.le_of_eq (one_mul' _))

theorem ar3 (M A c : Nat) : M * (A * c) = c * (M * A) := by
  rw [<- Found.Pnp99.mul_assoc' M A c, Nat.mul_comm (M * A) c]

theorem per_k (N l s : Nat) (F : List (List (Nat × Nat))) (k : Nat) (M : List (List (List Nat))) (A : List (List Nat)) :
    lsum (fun rho => lsum (fun g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a) A) M)
      (allSeq (N + 1) (N + 1))) (allSeq (N + 1) (N + 1)) <=
      lsum (fun g => bv (inR N (l + k) g)) (allSeq (N + 1) (N + 1)) * bv (Nat.ble s (k + k)) * (M.length * A.length) := by
  have hA : forall g mk, lsum (fun rho => lsum (fun a => Tm N l s F rho k g mk a) A) (allSeq (N + 1) (N + 1)) <=
      A.length * bv (cg N l s k g) := fun g mk =>
    Nat.le_trans (swap_le (fun rho a => Tm N l s F rho k g mk a) (allSeq (N + 1) (N + 1)) A (fun _ => bv (cg N l s k g))
      (fun a _ => tm_sum N l s F k g mk a)) (Nat.le_of_eq (lsum_const_eq _ A))
  have hM : forall g, lsum (fun rho => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a) A) M)
      (allSeq (N + 1) (N + 1)) <= M.length * (A.length * bv (cg N l s k g)) := fun g =>
    Nat.le_trans (swap_le (fun rho mk => lsum (fun a => Tm N l s F rho k g mk a) A) (allSeq (N + 1) (N + 1)) M
      (fun _ => A.length * bv (cg N l s k g)) (fun mk _ => hA g mk)) (Nat.le_of_eq (lsum_const_eq _ M))
  have hG := swap_le (fun rho g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a) A) M)
    (allSeq (N + 1) (N + 1)) (allSeq (N + 1) (N + 1)) (fun g => M.length * (A.length * bv (cg N l s k g)))
    (fun g _ => hM g)
  have e1 : lsum (fun g => M.length * (A.length * bv (cg N l s k g))) (allSeq (N + 1) (N + 1)) =
      lsum (fun g => bv (cg N l s k g) * (M.length * A.length)) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun g _ => ar3 _ _ _)
  have e3 : lsum (fun g => bv (cg N l s k g)) (allSeq (N + 1) (N + 1)) =
      lsum (fun g => bv (inR N (l + k) g) * bv (Nat.ble s (k + k))) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun g _ => bv_and (inR N (l + k) g) (Nat.ble s (k + k)))
  have e2 := e3.trans (lsum_mul_r (fun g => bv (inR N (l + k) g)) (bv (Nat.ble s (k + k))) (allSeq (N + 1) (N + 1)))
  exact Nat.le_trans hG (Nat.le_of_eq (e1.trans ((lsum_mul_r (fun g => bv (cg N l s k g)) (M.length * A.length)
    (allSeq (N + 1) (N + 1))).trans (congrArg (fun z => z * (M.length * A.length)) e2))))

/-- The counting form of the matching switching lemma. -/
theorem switch_count (N l m w s : Nat) (hlm : l + m = N) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Found.Pnp115.Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inR N l rho && badB N s F rho)) (allSeq (N + 1) (N + 1)) <=
    lsum (fun k => cntR N (l + k) * bv (Nat.ble s (k + k)) *
      ((codeM w s).length * (codeA (w + w + (m + 1 + m)) s).length)) (rng (m + 1)) :=
  Nat.le_trans (bad_wit N l m w s hlm F hFt hFr)
    (swap_le (fun rho k => lsum (fun g => lsum (fun mk => lsum (fun a => Tm N l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)))
      (allSeq (N + 1) (N + 1)) (rng (m + 1))
      (fun k => cntR N (l + k) * bv (Nat.ble s (k + k)) * ((codeM w s).length * (codeA (w + w + (m + 1 + m)) s).length))
      (fun k _ => per_k N l s F k (codeM w s) (codeA (w + w + (m + 1 + m)) s)))

end Found.Pnp154

#print axioms Found.Pnp154.msz_le
#print axioms Found.Pnp154.fv_bound
#print axioms Found.Pnp154.eqS_sub
#print axioms Found.Pnp154.eqS_of
#print axioms Found.Pnp154.uniq
#print axioms Found.Pnp154.bad_wit
#print axioms Found.Pnp154.swap_le
#print axioms Found.Pnp154.tm_sum
#print axioms Found.Pnp154.ar3
#print axioms Found.Pnp154.per_k
#print axioms Found.Pnp154.switch_count
