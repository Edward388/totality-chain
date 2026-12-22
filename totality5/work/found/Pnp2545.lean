/-
  T330 piece 2545. found/Pnp2545 -- chain 6-7, RedPP step 5f: the literals of one witness-length block are bounded.
  Every literal of the CNF wl C o n l x of Pnp2539 has tag below 4 and index below
  M = mOf n l + (sizeC C + (|C| + 2)) (wl_bd). The Tseitin translation uses node indices below k + gates
  (ts_cnt, ts_bd), wires below the wire count (clip, wv_mono), inputs below the normalised input length (iv_nrm), the
  constant (3, 0), the output wire nO C o < |nC| = |C| + 1, and unit clauses on inputs below mOf n l. Normalisation keeps
  the gate count (gates_nrm, size_nC). This is the tag bound that Pnp2541.or_sat needs and the index bound for the
  width W of the Sigma_3 encoding.
    * BdV, l0, l1, l2, l3, IVn, a3, ts_cnt, le_l, le_r, ts_bd, iv_clip, gates_clip, wv_mono, iv_mono, AllIV, a4, a5, tsC_bd, kc_bd,
      iv_nrm, gates_nrm, size_nrmC, size_nC, len_nC, iv_nrmC, iv_app, iv_allmono, units_bd, wl_bd.
  CIC dependence: none.
-/
import found.Pnp2539
import found.Pnp2521
import lib.Semi
namespace Found.Pnp2545
set_option autoImplicit false
open LibAccCoEdCnf (Lit)
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2527 (ts ng lv)
open Found.Pnp2529 (clip WV wv_clip tsC eqCl ClP CnfP cnfP_app)
open Found.Pnp2519 (ltB ltB_t nrm nrmC pl len_nrmC)
open Found.Pnp2535 (nC nO nO_lt)
open Found.Pnp2533 (unitsF)
open Found.Pnp2539 (mOf wl)

/-- Tag below 4, index below M. -/
def BdV (M : Nat) (v : Prod Nat Nat) : Prop := v.1 < 4 /\ v.2 < M

theorem l0 : 0 < 4 := Nat.zero_lt_succ 3
theorem l1 : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
theorem l2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
theorem l3 : 3 < 4 := Nat.lt_succ_self 3

/-- All input indices are below M. -/
def IVn (M : Nat) : FmV (Sum Nat Nat) -> Prop
  | .var (.inl i) => i < M
  | .var (.inr _) => True
  | .cst _ => True
  | .neg f => IVn M f
  | .and f g => IVn M f /\ IVn M g
  | .or f g => IVn M f /\ IVn M g

theorem a3 (k a b : Nat) : k + a + b + 1 = k + (a + b + 1) := by lib_nat

theorem ts_cnt : forall (f : FmV (Sum Nat Nat)) (k : Nat), (ts f k).2.2 = k + gatesV f
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .neg f, k => ts_cnt f k
  | .and f g, k => by
    show (ts g (ts f k).2.2).2.2 + 1 = k + (gatesV f + gatesV g + 1)
    rw [ts_cnt g, ts_cnt f]; exact a3 _ _ _
  | .or f g, k => by
    show (ts g (ts f k).2.2).2.2 + 1 = k + (gatesV f + gatesV g + 1)
    rw [ts_cnt g, ts_cnt f]; exact a3 _ _ _

theorem le_l (k a b : Nat) (M : Nat) (h : k + (a + b + 1) <= M) : k + a <= M :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right a b) (Nat.le_succ _)) k) h

theorem le_r (k a b : Nat) (M : Nat) (h : k + (a + b + 1) <= M) : k + a + b < M := by
  rw [← a3] at h; exact h

theorem ts_bd (M : Nat) (hM : 0 < M) : forall (f : FmV (Sum Nat Nat)) (k : Nat), IVn M f -> WV M f ->
    k + gatesV f <= M -> CnfP (BdV M) (ts f k).1 /\ BdV M (ts f k).2.1.2
  | .var (.inl _), _, hi, _, _ => ⟨trivial, l0, hi⟩
  | .var (.inr _), _, _, hw, _ => ⟨trivial, l2, hw⟩
  | .cst _, _, _, _, _ => ⟨trivial, l3, hM⟩
  | .neg f, k, hi, hw, hk => ts_bd M hM f k hi hw hk
  | .and f g, k, hi, hw, hk => by
    have hf := ts_bd M hM f k hi.1 hw.1 (le_l k _ _ M hk)
    have hg := ts_bd M hM g (ts f k).2.2 hi.2 hw.2 (by rw [ts_cnt]; exact Nat.le_of_lt (le_r k _ _ M hk))
    have hz : (ts g (ts f k).2.2).2.2 < M := by rw [ts_cnt, ts_cnt]; exact le_r k _ _ M hk
    exact ⟨cnfP_app _ _ _ hf.1 (cnfP_app _ _ _ hg.1 ⟨⟨⟨l1, hz⟩, hf.2, trivial⟩, ⟨⟨l1, hz⟩, hg.2, trivial⟩,
      ⟨⟨l1, hz⟩, hf.2, hg.2, trivial⟩, trivial⟩), l1, hz⟩
  | .or f g, k, hi, hw, hk => by
    have hf := ts_bd M hM f k hi.1 hw.1 (le_l k _ _ M hk)
    have hg := ts_bd M hM g (ts f k).2.2 hi.2 hw.2 (by rw [ts_cnt]; exact Nat.le_of_lt (le_r k _ _ M hk))
    have hz : (ts g (ts f k).2.2).2.2 < M := by rw [ts_cnt, ts_cnt]; exact le_r k _ _ M hk
    exact ⟨cnfP_app _ _ _ hf.1 (cnfP_app _ _ _ hg.1 ⟨⟨⟨l1, hz⟩, hf.2, trivial⟩, ⟨⟨l1, hz⟩, hg.2, trivial⟩,
      ⟨⟨l1, hz⟩, hf.2, hg.2, trivial⟩, trivial⟩), l1, hz⟩

theorem iv_clip (M w : Nat) : forall f : FmV (Sum Nat Nat), IVn M f -> IVn M (clip w f)
  | .var (.inl _), h => h
  | .var (.inr u), _ => by
    show IVn M (cond (ltB u w) (FmV.var (Sum.inr u)) (FmV.cst false))
    cases ltB u w with
    | true => trivial
    | false => trivial
  | .cst _, _ => trivial
  | .neg f, h => iv_clip M w f h
  | .and f g, h => ⟨iv_clip M w f h.1, iv_clip M w g h.2⟩
  | .or f g, h => ⟨iv_clip M w f h.1, iv_clip M w g h.2⟩

theorem gates_clip (w : Nat) : forall f : FmV (Sum Nat Nat), gatesV (clip w f) = gatesV f
  | .var (.inl _) => rfl
  | .var (.inr u) => by
    show gatesV (cond (ltB u w) (FmV.var (Sum.inr u)) (FmV.cst false)) = 0
    cases ltB u w with
    | true => rfl
    | false => rfl
  | .cst _ => rfl
  | .neg f => gates_clip w f
  | .and f g => by
    show gatesV (clip w f) + gatesV (clip w g) + 1 = gatesV f + gatesV g + 1
    rw [gates_clip w f, gates_clip w g]
  | .or f g => by
    show gatesV (clip w f) + gatesV (clip w g) + 1 = gatesV f + gatesV g + 1
    rw [gates_clip w f, gates_clip w g]

theorem wv_mono (w M : Nat) (h : w <= M) : forall f : FmV (Sum Nat Nat), WV w f -> WV M f
  | .var (.inl _), _ => trivial
  | .var (.inr _), hf => Nat.lt_of_lt_of_le hf h
  | .cst _, _ => trivial
  | .neg f, hf => wv_mono w M h f hf
  | .and f g, hf => ⟨wv_mono w M h f hf.1, wv_mono w M h g hf.2⟩
  | .or f g, hf => ⟨wv_mono w M h f hf.1, wv_mono w M h g hf.2⟩

theorem iv_mono (n M : Nat) (h : n <= M) : forall f : FmV (Sum Nat Nat), IVn n f -> IVn M f
  | .var (.inl _), hf => Nat.lt_of_lt_of_le hf h
  | .var (.inr _), _ => trivial
  | .cst _, _ => trivial
  | .neg f, hf => iv_mono n M h f hf
  | .and f g, hf => ⟨iv_mono n M h f hf.1, iv_mono n M h g hf.2⟩
  | .or f g, hf => ⟨iv_mono n M h f hf.1, iv_mono n M h g hf.2⟩

def AllIV (M : Nat) : Circ -> Prop
  | [] => True
  | f :: C => IVn M f /\ AllIV M C

theorem a4 (w c : Nat) : w + (c + 1) = w + 1 + c := by lib_nat

theorem a5 (k g s : Nat) : k + g + s <= k + (g + 1 + s) := by
  rw [show k + (g + 1 + s) = (k + g + s) + 1 by lib_nat]; exact Nat.le_succ _

theorem tsC_bd (M : Nat) (hM : 0 < M) : forall (C : Circ) (w k : Nat), AllIV M C -> w + C.length <= M ->
    k + sizeC C <= M -> CnfP (BdV M) (tsC C w k)
  | [], _, _, _, _, _ => trivial
  | f :: C, w, k, hi, hw, hk => by
    show CnfP (BdV M) ((ts (clip w f) k).1 ++ (eqCl w (ts (clip w f) k).2.1 ++ tsC C (w + 1) (ts (clip w f) k).2.2))
    have hwM : w < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self w)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le C.length)) w)) hw
    have hkg : k + gatesV (clip w f) <= M := by
      rw [gates_clip]; exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (sizeC C)) (a5 k _ _)) hk
    have ht := ts_bd M hM (clip w f) k (iv_clip M w f hi.1) (wv_mono w M (Nat.le_of_lt hwM) _ (wv_clip w f)) hkg
    refine cnfP_app _ _ _ ht.1 (cnfP_app _ _ _ ⟨⟨⟨l2, hwM⟩, ht.2, trivial⟩, ⟨⟨l2, hwM⟩, ht.2, trivial⟩, trivial⟩ ?_)
    refine tsC_bd M hM C (w + 1) _ hi.2 (by rw [← a4]; exact hw) ?_
    rw [ts_cnt, gates_clip]; exact Nat.le_trans (a5 k _ _) hk

theorem kc_bd (M : Nat) (hM : 0 < M) (C : Circ) (o : Nat) (hi : AllIV M C) (hw : C.length <= M) (hk : sizeC C <= M)
    (ho : o < M) : CnfP (BdV M) (Found.Pnp2531.KC C o) :=
  cnfP_app _ _ _ (tsC_bd M hM C 0 0 hi (by rw [Nat.zero_add]; exact hw) (by rw [Nat.zero_add]; exact hk))
    ⟨⟨⟨l2, ho⟩, trivial⟩, ⟨⟨l3, hM⟩, trivial⟩, trivial⟩

theorem iv_nrm (n p : Nat) : forall (b : Bool) (g : FmV (Sum Nat Nat)), IVn n (nrm n p b g)
  | b, .var (.inl i) => by
    show IVn n (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b))
    cases h : ltB i n with
    | true => cases b with
      | false => exact ltB_t i n h
      | true => exact ltB_t i n h
    | false => trivial
  | b, .var (.inr w) => by
    show IVn n (cond (ltB w p) (pl b (FmV.var (Sum.inr w))) (FmV.cst b))
    cases ltB w p with
    | true => cases b with
      | false => trivial
      | true => trivial
    | false => trivial
  | _, .cst _ => trivial
  | b, .neg f => iv_nrm n p (!b) f
  | false, .and f g => ⟨iv_nrm n p false f, iv_nrm n p false g⟩
  | true, .and f g => ⟨iv_nrm n p true f, iv_nrm n p true g⟩
  | false, .or f g => ⟨iv_nrm n p false f, iv_nrm n p false g⟩
  | true, .or f g => ⟨iv_nrm n p true f, iv_nrm n p true g⟩

theorem gates_nrm (n p : Nat) : forall (b : Bool) (g : FmV (Sum Nat Nat)), gatesV (nrm n p b g) = gatesV g
  | b, .var (.inl i) => by
    show gatesV (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)) = 0
    cases ltB i n with
    | true => cases b with
      | false => rfl
      | true => rfl
    | false => rfl
  | b, .var (.inr w) => by
    show gatesV (cond (ltB w p) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)) = 0
    cases ltB w p with
    | true => cases b with
      | false => rfl
      | true => rfl
    | false => rfl
  | _, .cst _ => rfl
  | b, .neg f => gates_nrm n p (!b) f
  | false, .and f g => by
    show gatesV (nrm n p false f) + gatesV (nrm n p false g) + 1 = gatesV f + gatesV g + 1
    rw [gates_nrm n p false f, gates_nrm n p false g]
  | true, .and f g => by
    show gatesV (nrm n p true f) + gatesV (nrm n p true g) + 1 = gatesV f + gatesV g + 1
    rw [gates_nrm n p true f, gates_nrm n p true g]
  | false, .or f g => by
    show gatesV (nrm n p false f) + gatesV (nrm n p false g) + 1 = gatesV f + gatesV g + 1
    rw [gates_nrm n p false f, gates_nrm n p false g]
  | true, .or f g => by
    show gatesV (nrm n p true f) + gatesV (nrm n p true g) + 1 = gatesV f + gatesV g + 1
    rw [gates_nrm n p true f, gates_nrm n p true g]

theorem size_nrmC (n : Nat) : forall (k : Nat) (C : Circ), sizeC (nrmC n k C) = sizeC C
  | _, [] => rfl
  | k, g :: C => by
    show gatesV (nrm n k false g) + 1 + sizeC (nrmC n (k + 1) C) = gatesV g + 1 + sizeC C
    rw [gates_nrm, size_nrmC n (k + 1) C]

theorem size_nC (n : Nat) (C : Circ) : sizeC (nC n C) = sizeC C + 1 := by
  show sizeC (nrmC n 0 C ++ [FmV.cst false]) = sizeC C + 1
  rw [Found.Pnp2521.size_snoc, size_nrmC]; rfl

theorem len_nC (n : Nat) (C : Circ) : (nC n C).length = C.length + 1 := by
  show (nrmC n 0 C ++ [FmV.cst false]).length = C.length + 1
  rw [Found.Pnp650.len_app, len_nrmC]; rfl

theorem iv_nrmC (n : Nat) : forall (k : Nat) (C : Circ), AllIV n (nrmC n k C)
  | _, [] => trivial
  | k, g :: C => ⟨iv_nrm n k false g, iv_nrmC n (k + 1) C⟩

theorem iv_app (M : Nat) : forall A B : Circ, AllIV M A -> AllIV M B -> AllIV M (A ++ B)
  | [], _, _, hb => hb
  | _ :: A, B, ha, hb => ⟨ha.1, iv_app M A B ha.2 hb⟩

theorem iv_allmono (n M : Nat) (h : n <= M) : forall C : Circ, AllIV n C -> AllIV M C
  | [], _ => trivial
  | f :: C, hc => ⟨iv_mono n M h f hc.1, iv_allmono n M h C hc.2⟩

theorem units_bd (M : Nat) (x : Nat -> Bool) (p : Nat -> Option (Sum Bool Nat)) :
    forall N : Nat, N <= M -> CnfP (BdV M) (unitsF x p N)
  | 0, _ => trivial
  | i + 1, h => by
    have ih := units_bd M x p i (Nat.le_of_succ_le h)
    show CnfP (BdV M) (match p i with
      | none => unitsF x p i
      | some s => [(LibAccBinCnf.fillB x s, (0, i))] :: unitsF x p i)
    cases p i with
    | none => exact ih
    | some _ => exact ⟨⟨⟨l0, Nat.lt_of_succ_le h⟩, trivial⟩, ih⟩

/-- **Every literal of one witness-length block has tag below 4 and index below M.** -/
theorem wl_bd (C : Circ) (o n l : Nat) (x : List Bool) :
    CnfP (BdV (mOf n l + (sizeC C + (C.length + 2)))) (wl C o n l x) := by
  generalize hM : mOf n l + (sizeC C + (C.length + 2)) = M
  have hm : mOf n l <= M := by rw [← hM]; exact Nat.le_add_right _ _
  have h1 : C.length + 2 <= M := by
    rw [← hM]; exact Nat.le_trans (Nat.le_add_left _ (sizeC C)) (Nat.le_add_left _ _)
  have h2 : sizeC C + 1 <= M := by
    rw [← hM]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 (C.length + 1)) _) (Nat.le_add_left _ _)
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h1
  refine cnfP_app _ _ _ (kc_bd M hM0 (nC (mOf n l) C) (nO C o) ?_ ?_ ?_ ?_) (units_bd M _ _ _ hm)
  · exact iv_allmono _ M hm _ (iv_app _ _ _ (iv_nrmC _ 0 C) ⟨trivial, trivial⟩)
  · rw [len_nC]; exact Nat.le_trans (Nat.le_succ _) h1
  · rw [size_nC]; exact h2
  · exact Nat.lt_of_lt_of_le (nO_lt (mOf n l) C o) (by rw [len_nC]; exact Nat.le_trans (Nat.le_succ _) h1)

end Found.Pnp2545

#print axioms Found.Pnp2545.l0
#print axioms Found.Pnp2545.l1
#print axioms Found.Pnp2545.l2
#print axioms Found.Pnp2545.l3
#print axioms Found.Pnp2545.a3
#print axioms Found.Pnp2545.ts_cnt
#print axioms Found.Pnp2545.le_l
#print axioms Found.Pnp2545.le_r
#print axioms Found.Pnp2545.ts_bd
#print axioms Found.Pnp2545.iv_clip
#print axioms Found.Pnp2545.gates_clip
#print axioms Found.Pnp2545.wv_mono
#print axioms Found.Pnp2545.iv_mono
#print axioms Found.Pnp2545.a4
#print axioms Found.Pnp2545.a5
#print axioms Found.Pnp2545.tsC_bd
#print axioms Found.Pnp2545.kc_bd
#print axioms Found.Pnp2545.iv_nrm
#print axioms Found.Pnp2545.gates_nrm
#print axioms Found.Pnp2545.size_nrmC
#print axioms Found.Pnp2545.size_nC
#print axioms Found.Pnp2545.len_nC
#print axioms Found.Pnp2545.iv_nrmC
#print axioms Found.Pnp2545.iv_app
#print axioms Found.Pnp2545.iv_allmono
#print axioms Found.Pnp2545.units_bd
#print axioms Found.Pnp2545.wl_bd
