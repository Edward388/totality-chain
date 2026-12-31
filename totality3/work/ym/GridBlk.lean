/-
  ym/GridBlk — T45, CL1-b3 (Band0, region of BandP, step 47m-15ed): **the grid sum over blocks of three coordinates**.
  The box has n coordinates and N links off the tree; the link m has the three coordinates p m, q m, r m, and every coordinate belongs to exactly one link.
    same     two lists without repetition and with the same entries are rearrangements of each other
    blocks   **the grid sum of the product over the links of f_m(x_p, x_q, x_r) is the product of the sums S3 f_m over three numbers**
    pn_lo, pn_hi   bounds for a product over the links from bounds for each link
  The coordinates of the box are not put in here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PeakTwo

namespace GridBlk

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open BlockSum (sN)
open PivGau (Vn JJ)
open PivGrid (J1)
open GridIt
open LinkSum (S3)

theorem p_rf : ∀ l : List Nat, List.Perm l l
  | [] => .nil
  | a :: l => .cons a (p_rf l)

/-- no repetition -/
def Nd : List Nat → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → b ≠ a) ∧ Nd l

/-- an entry taken to the front -/
theorem front (a : Nat) : ∀ L : List Nat, a ∈ L → Nd L → ∃ M, List.Perm (a :: M) L ∧ Nd M ∧ (∀ b, b ∈ M → b ∈ L ∧ b ≠ a) ∧ (∀ b, b ∈ L → b ≠ a → b ∈ M)
  | [], h, _ => nomatch h
  | c :: L, h, d => by
    cases Nat.decEq c a with
    | isTrue e =>
      subst e
      refine ⟨L, p_rf _, d.2, fun b hb => ⟨List.Mem.tail _ hb, d.1 b hb⟩, fun b hb n => ?_⟩
      cases hb with
      | head => exact absurd rfl n
      | tail _ k => exact k
    | isFalse n =>
      have h' : a ∈ L := by
        cases h with
        | head => exact absurd rfl n
        | tail _ k => exact k
      obtain ⟨M, p, m1, m2, m3⟩ := front a L h' d.2
      refine ⟨c :: M, .trans (.swap c a M) (.cons c p), ⟨fun b hb => d.1 b (m2 b hb).1, m1⟩, fun b hb => ?_, fun b hb k => ?_⟩
      · cases hb with
        | head => exact ⟨List.Mem.head _, n⟩
        | tail _ k => exact ⟨List.Mem.tail _ (m2 b k).1, (m2 b k).2⟩
      · cases hb with
        | head => exact List.Mem.head _
        | tail _ j => exact List.Mem.tail _ (m3 b j k)

/-- **the same entries** -/
theorem same : ∀ l L : List Nat, Nd l → Nd L → (∀ a, a ∈ l → a ∈ L) → (∀ a, a ∈ L → a ∈ l) → List.Perm l L
  | [], [], _, _, _, _ => .nil
  | [], a :: _, _, _, _, h => nomatch h a (List.Mem.head _)
  | a :: l, L, d, e, h, k => by
    obtain ⟨M, p, m1, m2, m3⟩ := front a L (h a (List.Mem.head _)) e
    refine .trans (.cons a (same l M d.2 m1 (fun b hb => m3 b (h b (List.Mem.tail _ hb)) (d.1 b hb)) (fun b hb => ?_))) p
    have t := m2 b hb
    have s := k b t.1
    cases s with
    | head => exact absurd rfl t.2
    | tail _ s => exact s

theorem mem_l (a : Nat) (L : List Nat) : ∀ l : List Nat, a ∈ l → a ∈ l ++ L
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_l a L l h)
theorem mem_r (a : Nat) (L : List Nat) (h : a ∈ L) : ∀ l : List Nat, a ∈ l ++ L
  | [] => h
  | _ :: l => .tail _ (mem_r a L h l)

theorem up_lt : ∀ n a, a ∈ GridIt.up n → a < n
  | 0, _, h => nomatch h
  | n + 1, a, h => by
    have k : ∀ l : List Nat, (∀ b, b ∈ l → b < n) → a ∈ l ++ [n] → a < n + 1 := fun l => by
      induction l with
      | nil =>
        intro _ q
        cases q with
        | head => exact Nat.lt_succ_self _
        | tail _ q => exact nomatch q
      | cons c l ih =>
        intro s q
        cases q with
        | head => exact Nat.lt_succ_of_lt (s _ (List.Mem.head _))
        | tail _ q => exact ih (fun b hb => s b (List.Mem.tail _ hb)) q
    exact k (GridIt.up n) (fun b hb => up_lt n b hb) h
theorem lt_up : ∀ n a, a < n → a ∈ GridIt.up n
  | 0, a, h => absurd h (Nat.not_lt_zero a)
  | n + 1, a, h => by
    cases Nat.lt_or_ge a n with
    | inl k => exact mem_l a [n] (GridIt.up n) (lt_up n a k)
    | inr k =>
      have e : a = n := Nat.le_antisymm (Nat.le_of_lt_succ h) k
      subst e
      exact mem_r _ _ (List.Mem.head _) _
theorem nd_ap (n : Nat) : ∀ l : List Nat, Nd l → (∀ a, a ∈ l → a < n) → Nd (l ++ [n])
  | [], _, _ => ⟨(fun _ h => nomatch h), trivial⟩
  | a :: l, d, h => ⟨fun b hb => by
      have k : ∀ m : List Nat, (∀ c, c ∈ m → c ≠ a) → b ∈ m ++ [n] → b ≠ a := fun m => by
        induction m with
        | nil =>
          intro _ q
          cases q with
          | head => exact fun e => Nat.lt_irrefl n (by
              have := h a (List.Mem.head _)
              rw [← e] at this
              exact this)
          | tail _ q => exact nomatch q
        | cons c m ih =>
          intro s q
          cases q with
          | head => exact s _ (List.Mem.head _)
          | tail _ q => exact ih (fun b hb => s b (List.Mem.tail _ hb)) q
      exact k l d.1 hb, nd_ap n l d.2 (fun c hc => h c (List.Mem.tail _ hc))⟩
theorem up_nd : ∀ n, Nd (GridIt.up n)
  | 0 => trivial
  | n + 1 => nd_ap n (GridIt.up n) (up_nd n) (up_lt n)

/-! ## the blocks -/

section
variable (p q r : Nat → Nat) (f : Nat → Nat → Nat → Nat → Q)

/-- the blocks of the first N links -/
def Bl : Nat → List (List Nat × ((Nat → Nat) → Q))
  | 0 => []
  | m + 1 => ([p m, q m, r m], fun x => f m (x (p m)) (x (q m)) (x (r m))) :: Bl m

/-- a product over the first N links -/
def Pn (g : Nat → Q) : Nat → Q
  | 0 => ratR.one
  | m + 1 => ratR.mul (g m) (Pn g m)

theorem pf_b (x : Nat → Nat) : ∀ N, pf (Bl p q r f N) x = Pn (fun m => f m (x (p m)) (x (q m)) (x (r m))) N
  | 0 => rfl
  | m + 1 => congrArg (ratR.mul _) (pf_b x m)

theorem fl_m (a : Nat) : ∀ N, a ∈ fl (Bl p q r f N) → ∃ m, m < N ∧ (a = p m ∨ a = q m ∨ a = r m)
  | 0, h => nomatch h
  | N + 1, h => by
    cases h with
    | head => exact ⟨N, Nat.lt_succ_self N, Or.inl rfl⟩
    | tail _ h =>
      cases h with
      | head => exact ⟨N, Nat.lt_succ_self N, Or.inr (Or.inl rfl)⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨N, Nat.lt_succ_self N, Or.inr (Or.inr rfl)⟩
        | tail _ h =>
          obtain ⟨m, hm, k⟩ := fl_m a N h
          exact ⟨m, Nat.lt_succ_of_lt hm, k⟩
theorem m_fl (a m : Nat) : ∀ N, m < N → (a = p m ∨ a = q m ∨ a = r m) → a ∈ fl (Bl p q r f N)
  | 0, h, _ => absurd h (Nat.not_lt_zero m)
  | N + 1, h, k => by
    cases Nat.lt_or_ge m N with
    | inl l => exact .tail _ (.tail _ (.tail _ (m_fl a m N l k)))
    | inr l =>
      have e : m = N := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      subst e
      cases k with
      | inl k => rw [k]; exact .head _
      | inr k =>
        cases k with
        | inl k => rw [k]; exact .tail _ (.head _)
        | inr k => rw [k]; exact .tail _ (.tail _ (.head _))

/-- no coordinate belongs to two links or twice to one -/
def Di (N : Nat) : Prop := ∀ m l, m < N → l < N → (p m = p l → m = l) ∧ (q m = q l → m = l) ∧ (r m = r l → m = l) ∧ p m ≠ q l ∧ p m ≠ r l ∧ q m ≠ r l

theorem di_s (N : Nat) (h : Di p q r (N + 1)) : Di p q r N := fun m l a b => h m l (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)

/-- the coordinates of the last link are new -/
theorem new (N : Nat) (h : Di p q r (N + 1)) (a c : Nat) (ha : a = p N ∨ a = q N ∨ a = r N) (hc : c ∈ fl (Bl p q r f N)) : c ≠ a := by
  obtain ⟨m, hm, k⟩ := fl_m p q r f c N hc
  have n : m ≠ N := fun e => by
    rw [e] at hm
    exact Nat.lt_irrefl _ hm
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h m N (Nat.lt_succ_of_lt hm) (Nat.lt_succ_self N)
  obtain ⟨_, _, _, b4, b5, b6⟩ := h N m (Nat.lt_succ_self N) (Nat.lt_succ_of_lt hm)
  intro e
  cases ha with
  | inl ha =>
    cases k with
    | inl k => exact n (a1 (k.symm.trans (e.trans ha)))
    | inr k =>
      cases k with
      | inl k => exact b4 (ha.symm.trans (e.symm.trans k))
      | inr k => exact b5 (ha.symm.trans (e.symm.trans k))
  | inr ha =>
    cases ha with
    | inl ha =>
      cases k with
      | inl k => exact a4 (k.symm.trans (e.trans ha))
      | inr k =>
        cases k with
        | inl k => exact n (a2 (k.symm.trans (e.trans ha)))
        | inr k => exact b6 (ha.symm.trans (e.symm.trans k))
    | inr ha =>
      cases k with
      | inl k => exact a5 (k.symm.trans (e.trans ha))
      | inr k =>
        cases k with
        | inl k => exact a6 (k.symm.trans (e.trans ha))
        | inr k => exact n (a3 (k.symm.trans (e.trans ha)))

theorem fl_nd : ∀ N, Di p q r N → Nd (fl (Bl p q r f N))
  | 0, _ => trivial
  | N + 1, h => by
    obtain ⟨_, _, _, a4, a5, a6⟩ := h N N (Nat.lt_succ_self N) (Nat.lt_succ_self N)
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => new p q r f N h _ b (Or.inr (Or.inr rfl)) hb, fl_nd N (di_s p q r N h)⟩
    · cases hb with
      | head => exact fun e => a4 e.symm
      | tail _ hb =>
        cases hb with
        | head => exact fun e => a5 e.symm
        | tail _ hb => exact new p q r f N h _ b (Or.inl rfl) hb
    · cases hb with
      | head => exact fun e => a6 e.symm
      | tail _ hb => exact new p q r f N h _ b (Or.inr (Or.inl rfl)) hb

theorem ok : ∀ N, Di p q r N → Ok (Bl p q r f N)
  | 0, _ => trivial
  | N + 1, h => by
    refine ⟨fun x y k => ?_, fun a ha x v => ?_, fun a ha => ⟨fun x v => ?_, fun c hc => new p q r f N h a c ?_ hc⟩, ok N (di_s p q r N h)⟩
    · show f N (x (p N)) (x (q N)) (x (r N)) = f N (y (p N)) (y (q N)) (y (r N))
      rw [k (p N), k (q N), k (r N)]
    · show f N (upd x a v (p N)) (upd x a v (q N)) (upd x a v (r N)) = f N (x (p N)) (x (q N)) (x (r N))
      rw [upd_n x a v _ (fun e => new p q r f N h (p N) a (Or.inl rfl) ha e.symm), upd_n x a v _ (fun e => new p q r f N h (q N) a (Or.inr (Or.inl rfl)) ha e.symm),
        upd_n x a v _ (fun e => new p q r f N h (r N) a (Or.inr (Or.inr rfl)) ha e.symm)]
    · rw [pf_b, pf_b]
      have ha' : a = p N ∨ a = q N ∨ a = r N := by
        cases ha with
        | head => exact Or.inl rfl
        | tail _ ha =>
          cases ha with
          | head => exact Or.inr (Or.inl rfl)
          | tail _ ha =>
            cases ha with
            | head => exact Or.inr (Or.inr rfl)
            | tail _ ha => exact nomatch ha
      have g : ∀ M, M ≤ N → Pn (fun m => f m (upd x a v (p m)) (upd x a v (q m)) (upd x a v (r m))) M = Pn (fun m => f m (x (p m)) (x (q m)) (x (r m))) M := fun M => by
        induction M with
        | zero => exact fun _ => rfl
        | succ M ih =>
          intro l
          show ratR.mul (f M (upd x a v (p M)) (upd x a v (q M)) (upd x a v (r M))) _ = ratR.mul (f M (x (p M)) (x (q M)) (x (r M))) _
          rw [ih (Nat.le_of_succ_le l), upd_n x a v _ (new p q r f N h a _ ha' (m_fl p q r f _ M N l (Or.inl rfl))), upd_n x a v _ (new p q r f N h a _ ha' (m_fl p q r f _ M N l (Or.inr (Or.inl rfl)))),
            upd_n x a v _ (new p q r f N h a _ ha' (m_fl p q r f _ M N l (Or.inr (Or.inr rfl))))]
      exact g N (Nat.le_refl N)
    · cases ha with
      | head => exact Or.inl rfl
      | tail _ ha =>
        cases ha with
        | head => exact Or.inr (Or.inl rfl)
        | tail _ ha =>
          cases ha with
          | head => exact Or.inr (Or.inr rfl)
          | tail _ ha => exact nomatch ha

/-- one block -/
theorem one (G : Nat) (x : Nat → Nat) (g : Nat → Nat → Nat → Q) (a b c : Nat) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : It G [a, b, c] (fun x => g (x a) (x b) (x c)) x = S3 G g := by
  refine sN_cg _ _ (fun u => sN_cg _ _ (fun v => sN_cg _ _ (fun w => ?_) G) G) G
  show g (upd (upd (upd x a u) b v) c w a) (upd (upd (upd x a u) b v) c w b) (upd (upd (upd x a u) b v) c w c) = g u v w
  rw [upd_e, upd_n _ c w a h2, upd_n _ b v a h1, upd_e, upd_n _ c w b h3, upd_e]

theorem pI_b (G : Nat) (x : Nat → Nat) : ∀ N, Di p q r N → pI G x (Bl p q r f N) = Pn (fun m => S3 G (f m)) N
  | 0, _ => rfl
  | N + 1, h => by
    obtain ⟨_, _, _, a4, a5, a6⟩ := h N N (Nat.lt_succ_self N) (Nat.lt_succ_self N)
    show ratR.mul (It G [p N, q N, r N] (fun x => f N (x (p N)) (x (q N)) (x (r N))) x) (pI G x (Bl p q r f N)) = ratR.mul (S3 G (f N)) (Pn (fun m => S3 G (f m)) N)
    rw [one G x (f N) _ _ _ a4 a5 a6, pI_b G x N (di_s p q r N h)]

/-- **the grid sum over the box** -/
theorem blocks (G n N : Nat) (x : Nat → Nat) (h : Di p q r N) (lt : ∀ m, m < N → p m < n ∧ q m < n ∧ r m < n) (cov : ∀ a, a < n → ∃ m, m < N ∧ (a = p m ∨ a = q m ∨ a = r m)) :
    JJ (J1 G) n (fun z => Pn (fun m => f m (fn x n z (p m)) (fn x n z (q m)) (fn x n z (r m))) N) = Pn (fun m => S3 G (f m)) N := by
  have e : ∀ y, Pn (fun m => f m (y (p m)) (y (q m)) (y (r m))) N = pf (Bl p q r f N) y := fun y => (pf_b p q r f y N).symm
  refine (jj G x n (fun y => Pn (fun m => f m (y (p m)) (y (q m)) (y (r m))) N)).trans ?_
  refine (it_cg G _ _ e (GridIt.up n) x).trans ?_
  have k := ok p q r f N h
  refine (perm G _ (pf_ex _ k) (same (GridIt.up n) (fl (Bl p q r f N)) (up_nd n) (fl_nd p q r f N h) (fun a ha => ?_) (fun a ha => ?_)) x).trans ?_
  · obtain ⟨m, hm, s⟩ := cov a (up_lt n a ha)
    exact m_fl p q r f a m N hm s
  · obtain ⟨m, hm, s⟩ := fl_m p q r f a N ha
    obtain ⟨l1, l2, l3⟩ := lt m hm
    refine lt_up n a ?_
    cases s with
    | inl s => rw [s]; exact l1
    | inr s =>
      cases s with
      | inl s => rw [s]; exact l2
      | inr s => rw [s]; exact l3
  · exact (prod G x _ k).trans (pI_b p q r f G x N h)
end

theorem pn_nn (g : Nat → Q) (g0 : ∀ m, ratO.le ratR.zero (g m)) : ∀ N, ratO.le ratR.zero (Pn g N)
  | 0 => RootLow.o1
  | N + 1 => ratO.mul_nonneg _ _ (g0 N) (pn_nn g g0 N)
/-- **bounds for the product** -/
theorem pn_hi (g : Nat → Q) (c : Q) (c0 : ratO.le ratR.zero c) (h : ∀ m, ratO.le ratR.zero (g m) ∧ ratO.le (g m) c) : ∀ N, ratO.le (Pn g N) (pl c N)
  | 0 => ratO.le_refl _
  | N + 1 => mm _ _ _ _ (h N).1 (pl_nn c c0 N) (h N).2 (pn_hi g c c0 h N)
theorem pn_lo (g : Nat → Q) (c : Q) (c0 : ratO.le ratR.zero c) : ∀ N, (∀ m, m < N → ratO.le c (g m)) → ratO.le (pl c N) (Pn g N)
  | 0, _ => ratO.le_refl _
  | N + 1, h => by
    have g0 : ∀ M, M ≤ N → ratO.le ratR.zero (Pn g M) := fun M => by
      induction M with
      | zero => exact fun _ => RootLow.o1
      | succ M ih => exact fun l => ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ c0 (h M (Nat.lt_succ_of_lt l))) (ih (Nat.le_of_succ_le l))
    exact mm _ _ _ _ c0 (g0 N (Nat.le_refl N)) (h N (Nat.lt_succ_self N)) (pn_lo g c c0 N (fun m hm => h m (Nat.lt_succ_of_lt hm)))

end GridBlk
#print axioms GridBlk.p_rf
#print axioms GridBlk.front
#print axioms GridBlk.same
#print axioms GridBlk.mem_l
#print axioms GridBlk.mem_r
#print axioms GridBlk.up_lt
#print axioms GridBlk.lt_up
#print axioms GridBlk.nd_ap
#print axioms GridBlk.up_nd
#print axioms GridBlk.pf_b
#print axioms GridBlk.fl_m
#print axioms GridBlk.m_fl
#print axioms GridBlk.di_s
#print axioms GridBlk.new
#print axioms GridBlk.fl_nd
#print axioms GridBlk.ok
#print axioms GridBlk.one
#print axioms GridBlk.pI_b
#print axioms GridBlk.blocks
#print axioms GridBlk.pn_nn
#print axioms GridBlk.pn_hi
#print axioms GridBlk.pn_lo
