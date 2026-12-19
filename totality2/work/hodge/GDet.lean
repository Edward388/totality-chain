/-
  hodge/GDet.lean — HODGE goal HC-T3c-3c (the determinant is Lipschitz in bounded entries): for two evaluations
  e1, e2 : F -> Q(i) of a k x k matrix of symbols (rows : List (List F), length k) whose entries are bounded
  componentwise by B and differ by at most delta (GBd, hodge/GBd), the determinants gdet k are bounded by pB B k and
  differ by at most dB B delta k, where
      pB 0 = 1,  pB (k+1) = sum_{j <= k} 2 B pB k,
      dB 0 = 0,  dB (k+1) = sum_{j <= k} 2 (delta pB k + B dB k).
  By the Laplace expansion of gdet as a list sum (gdet_sum, by definition), the bound of a list sum (GBd.gbd_gsum),
  the product bounds and induction on k.
    gbd_neg, gbd_sg, gbd_mul, gbd_self    componentwise bounds
    split, gbd_sub_mul                    a b - a' b' = (a - a') b + a' (b - b')
    nth_bd, erase_ev, map_erase           entries and minors of evaluated matrices
    gdet_sum                              the Laplace expansion as a list sum
    det_bd                                the statement
  Lean 4 core plus hodge/GBd, hodge/IteHand. Proofs by hand.
-/
import hodge.GBd
import hodge.IteHand

namespace GDet
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeRegroup GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem g_ext : ∀ (p q : GQ), p.1 = q.1 → p.2 = q.2 → p = q
  | (_, _), (_, _), rfl, rfl => rfl

theorem bd_neg (x L : Q) (h : Bd x L) : Bd (N x) L :=
  ⟨nn_eq _ (A L x) (by lib_ring) h.2, h.1⟩

theorem gbd_neg (z : GQ) (L : Q) (h : GBd z L) : GBd (gneg z) L :=
  ⟨bd_neg z.1 L h.1, bd_neg z.2 L h.2⟩

/-- The sign of the j-th Laplace term. -/
def sg (j : Nat) (t : GQ) : GQ := if j % 2 = 0 then t else gneg t

theorem gbd_sg (j : Nat) (t : GQ) (L : Q) (h : GBd t L) : GBd (sg j t) L := by
  unfold sg
  cases Nat.decEq (j % 2) 0 with
  | isTrue hj => rw [IteHand.ite_t hj]; exact h
  | isFalse hj => rw [IteHand.ite_f hj]; exact gbd_neg t L h

theorem neg_sub (t t' : GQ) : gsub (gneg t) (gneg t') = gneg (gsub t t') :=
  g_ext _ _ (show A (N t.1) (N (N t'.1)) = N (A t.1 (N t'.1)) by lib_ring)
    (show A (N t.2) (N (N t'.2)) = N (A t.2 (N t'.2)) by lib_ring)

theorem sg_sub (j : Nat) (t t' : GQ) : gsub (sg j t) (sg j t') = sg j (gsub t t') := by
  unfold sg
  cases Nat.decEq (j % 2) 0 with
  | isTrue hj => rw [IteHand.ite_t hj, IteHand.ite_t hj, IteHand.ite_t hj]
  | isFalse hj => rw [IteHand.ite_f hj, IteHand.ite_f hj, IteHand.ite_f hj, neg_sub]

/-- **|a b| <= 2 X Y componentwise.** -/
theorem gbd_mul (a b : GQ) (X Y : Q) (ha : GBd a X) (hb : GBd b Y) : GBd (gmul a b) (A (M X Y) (M X Y)) :=
  ⟨show Bd (A (M a.1 b.1) (N (M a.2 b.2))) _ from
      bd_add _ _ _ _ (bd_mul _ _ _ _ ha.1 hb.1) (bd_neg _ _ (bd_mul _ _ _ _ ha.2 hb.2)),
   show Bd (A (M a.1 b.2) (M a.2 b.1)) _ from
      bd_add _ _ _ _ (bd_mul _ _ _ _ ha.1 hb.2) (bd_mul _ _ _ _ ha.2 hb.1)⟩

theorem gbd_self (z : GQ) : GBd (gsub z z) ratR.zero :=
  ⟨show Bd (A z.1 (N z.1)) ratR.zero from
      ⟨nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero⟩,
   show Bd (A z.2 (N z.2)) ratR.zero from
      ⟨nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero⟩⟩

/-- **a b - a' b' = (a - a') b + a' (b - b').** -/
theorem split (a a' b b' : GQ) :
    gsub (gmul a b) (gmul a' b') = gadd (gmul (gsub a a') b) (gmul a' (gsub b b')) :=
  g_ext _ _
    (show A (A (M a.1 b.1) (N (M a.2 b.2))) (N (A (M a'.1 b'.1) (N (M a'.2 b'.2))))
        = A (A (M (A a.1 (N a'.1)) b.1) (N (M (A a.2 (N a'.2)) b.2)))
            (A (M a'.1 (A b.1 (N b'.1))) (N (M a'.2 (A b.2 (N b'.2))))) by lib_ring)
    (show A (A (M a.1 b.2) (M a.2 b.1)) (N (A (M a'.1 b'.2) (M a'.2 b'.1)))
        = A (A (M (A a.1 (N a'.1)) b.2) (M (A a.2 (N a'.2)) b.1))
            (A (M a'.1 (A b.2 (N b'.2))) (M a'.2 (A b.1 (N b'.1)))) by lib_ring)

/-- **|a b - a' b'| <= 2 (u Y + X v) componentwise.** -/
theorem gbd_sub_mul (a a' b b' : GQ) (X Y u v : Q) (haa : GBd (gsub a a') u) (hb : GBd b Y) (ha' : GBd a' X)
    (hbb : GBd (gsub b b') v) :
    GBd (gsub (gmul a b) (gmul a' b')) (A (A (M u Y) (M u Y)) (A (M X v) (M X v))) := by
  rw [split]
  exact gbd_add _ _ _ _ (gbd_mul _ _ _ _ haa hb) (gbd_mul _ _ _ _ ha' hbb)

/-- The entry conditions: both values bounded by B, their difference by delta. -/
def Ok (B δ : Q) (a a' : GQ) : Prop := GBd a B ∧ GBd a' B ∧ GBd (gsub a a') δ

theorem nth_bd {F : Type} (e1 e2 : F → GQ) (P : GQ → GQ → Prop) (h0 : P gzero gzero) :
    ∀ (l : List F) (j : Nat), (∀ x, x ∈ l → P (e1 x) (e2 x)) → P (nthD (l.map e1) j gzero) (nthD (l.map e2) j gzero)
  | [], _, _ => h0
  | x :: _, 0, h => h x (List.Mem.head _)
  | _ :: l, j + 1, h => nth_bd e1 e2 P h0 l j (fun y hy => h y (List.Mem.tail _ hy))

theorem erase_ev {F : Type} (e : F → GQ) : ∀ (r : List F) (j : Nat), eraseAt (r.map e) j = (eraseAt r j).map e
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | f :: r, j + 1 => by
    show e f :: eraseAt (r.map e) j = e f :: (eraseAt r j).map e
    rw [erase_ev e r j]

/-- The matrix of values of a matrix of symbols. -/
def ev {F : Type} (e : F → GQ) (rows : List (List F)) : List (List GQ) := rows.map (fun r => r.map e)

theorem map_erase {F : Type} (e : F → GQ) (j : Nat) : ∀ rest : List (List F),
    (ev e rest).map (fun r => eraseAt r j) = ev e (rest.map (fun r => eraseAt r j))
  | [] => rfl
  | r :: rest => by
    show eraseAt (r.map e) j :: (ev e rest).map (fun r => eraseAt r j)
      = (eraseAt r j).map e :: ev e (rest.map (fun r => eraseAt r j))
    rw [erase_ev e r j, map_erase e j rest]

theorem mem_erase {α : Type} {x : α} : ∀ (r : List α) (j : Nat), x ∈ eraseAt r j → x ∈ r
  | [], _, h => h
  | _ :: _, 0, h => List.Mem.tail _ h
  | a :: r, j + 1, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_erase r j h')

theorem mem_map_ex {α β : Type} (f : α → β) {y : β} : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- The j-th Laplace term. -/
def term (k : Nat) (row : List GQ) (rest : List (List GQ)) (j : Nat) : GQ :=
  sg j (gmul (nthD row j gzero) (gdet k (rest.map (fun r => eraseAt r j))))

/-- **The Laplace expansion as a list sum** (by definition). -/
theorem gdet_sum (k : Nat) (row : List GQ) (rest : List (List GQ)) :
    gdet (k + 1) (row :: rest) = gsumL (term k row rest) (List.range (k + 1)) := rfl

/-- The bound of the determinant. -/
def pB (B : Q) : Nat → Q
  | 0 => ratR.one
  | k + 1 => bsum (fun _ => A (M B (pB B k)) (M B (pB B k))) (List.range (k + 1))

/-- The bound of the difference of determinants. -/
def dB (B δ : Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => bsum (fun _ => A (A (M δ (pB B k)) (M δ (pB B k))) (A (M B (dB B δ k)) (M B (dB B δ k))))
      (List.range (k + 1))

theorem gbd_one : GBd gone ratR.one := by
  show Bd ratR.one ratR.one ∧ Bd ratR.zero ratR.one
  exact ⟨⟨nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, ratPos.nn_add _ _ ex_one_nn ex_one_nn⟩,
   ⟨nn_eq _ ratR.one (by lib_ring) ex_one_nn, nn_eq _ ratR.one (by lib_ring) ex_one_nn⟩⟩

/-- **Determinants of bounded, close matrices are bounded and close.** -/
theorem det_bd {F : Type} (e1 e2 : F → GQ) (B δ : Q) (hB : ratPos.nn B) (hδ : ratPos.nn δ) :
    ∀ (k : Nat) (rows : List (List F)), rows.length = k → (∀ r, r ∈ rows → ∀ x, x ∈ r → Ok B δ (e1 x) (e2 x)) →
      Ok (pB B k) (dB B δ k) (gdet k (ev e1 rows)) (gdet k (ev e2 rows))
  | 0, _, _, _ => ⟨gbd_one, gbd_one, gbd_self gone⟩
  | _ + 1, [], hl, _ => Nat.noConfusion hl
  | k + 1, row :: rest, hl, h => by
    have h0 : Ok B δ gzero gzero :=
      ⟨gbd_mono _ _ _ gbd_zero (nn_eq _ B (by lib_ring) hB), gbd_mono _ _ _ gbd_zero (nn_eq _ B (by lib_ring) hB),
       gbd_mono _ _ _ (gbd_self gzero) (nn_eq _ δ (by lib_ring) hδ)⟩
    have hrest : ∀ j, Ok (pB B k) (dB B δ k) (gdet k (ev e1 (rest.map (fun r => eraseAt r j))))
        (gdet k (ev e2 (rest.map (fun r => eraseAt r j)))) := fun j =>
      det_bd e1 e2 B δ hB hδ k (rest.map (fun r => eraseAt r j))
        ((len_map _ rest).trans (Nat.succ.inj hl))
        (fun r hr x hx => by
          obtain ⟨r0, hr0, e⟩ := mem_map_ex (fun r => eraseAt r j) rest hr
          rw [e] at hx
          exact h r0 (List.Mem.tail _ hr0) x (mem_erase r0 j hx))
    have hent : ∀ j, Ok B δ (nthD (row.map e1) j gzero) (nthD (row.map e2) j gzero) := fun j =>
      nth_bd e1 e2 (Ok B δ) h0 row j (fun x hx => h row (List.Mem.head _) x hx)
    have q1 : gdet (k + 1) (ev e1 (row :: rest)) = gsumL (term k (row.map e1) (ev e1 rest)) (List.range (k + 1)) := rfl
    have q2 : gdet (k + 1) (ev e2 (row :: rest)) = gsumL (term k (row.map e2) (ev e2 rest)) (List.range (k + 1)) := rfl
    have t1 : ∀ (e : F → GQ) (j : Nat), term k (row.map e) (ev e rest) j
        = sg j (gmul (nthD (row.map e) j gzero) (gdet k (ev e (rest.map (fun r => eraseAt r j))))) := by
      intro e j
      show sg j (gmul (nthD (row.map e) j gzero) (gdet k ((ev e rest).map (fun r => eraseAt r j)))) = _
      rw [map_erase e j rest]
    rw [q1, q2]
    refine ⟨?_, ?_, ?_⟩
    · exact gbd_gsum _ (fun _ => A (M B (pB B k)) (M B (pB B k))) (List.range (k + 1)) (fun j _ => by
        rw [t1 e1 j]
        exact gbd_sg j _ _ (gbd_mul _ _ _ _ (hent j).1 (hrest j).1))
    · exact gbd_gsum _ (fun _ => A (M B (pB B k)) (M B (pB B k))) (List.range (k + 1)) (fun j _ => by
        rw [t1 e2 j]
        exact gbd_sg j _ _ (gbd_mul _ _ _ _ (hent j).2.1 (hrest j).2.1))
    · rw [← gsum_sub]
      exact gbd_gsum _ (fun _ => A (A (M δ (pB B k)) (M δ (pB B k))) (A (M B (dB B δ k)) (M B (dB B δ k))))
        (List.range (k + 1)) (fun j _ => by
          show GBd (gsub (term k (row.map e1) (ev e1 rest) j) (term k (row.map e2) (ev e2 rest) j)) _
          rw [t1 e1 j, t1 e2 j, sg_sub]
          exact gbd_sg j _ _ (gbd_sub_mul _ _ _ _ _ _ _ _ (hent j).2.2 (hrest j).1 (hent j).2.1 (hrest j).2.2))

end GDet

#print axioms GDet.nn_eq
#print axioms GDet.g_ext
#print axioms GDet.bd_neg
#print axioms GDet.gbd_neg
#print axioms GDet.gbd_sg
#print axioms GDet.neg_sub
#print axioms GDet.sg_sub
#print axioms GDet.gbd_mul
#print axioms GDet.gbd_self
#print axioms GDet.split
#print axioms GDet.gbd_sub_mul
#print axioms GDet.nth_bd
#print axioms GDet.erase_ev
#print axioms GDet.map_erase
#print axioms GDet.mem_erase
#print axioms GDet.mem_map_ex
#print axioms GDet.len_map
#print axioms GDet.gdet_sum
#print axioms GDet.gbd_one
#print axioms GDet.det_bd
