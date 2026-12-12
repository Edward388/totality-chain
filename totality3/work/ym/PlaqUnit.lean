/-
  ym/PlaqUnit — T45C-g1 step 28 (plaquette weights, part 3): the unitarity equations of the first link and their
  values at a link of the box.
    UU, uRe, uIm           the matrix g* g of the first link and its defect entries Re(g*g − I)_kl, Im(g*g)_kl
    mem_uRe, mem_uIm       for k, l < N the defect entries are unitarity equations, hence equations of every G
    only_uRe, only_uIm     they use only the variables of the first link
    ev_uRe, ev_uIm         shifted by o they evaluate to Re(A*A)_kl − δ_kl and Im(A*A)_kl, A the matrix at o
  Lean 4 core only, no axioms.
-/
import ym.HaarGenJ
import ym.PlaqAlg
import lib.NatLe

namespace PlaqUnit

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg

/-- the matrix g* g of the first link -/
def UU (N : Nat) : CM := cmMul N (cmStar (cmVar N 0)) (cmVar N 0)

/-- Re(g* g − I)_kl -/
def uRe (N k l : Nat) : MP := mpSub (UU N k l).1 (cmOne k l).1

/-- Im(g* g)_kl -/
def uIm (N k l : Nat) : MP := (UU N k l).2

/-! ## list membership -/

theorem mem_app_l {α : Type} {b : α} : ∀ {l1 : List α} (l2 : List α), b ∈ l1 → b ∈ l1 ++ l2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: l1, l2, List.Mem.tail _ h => List.Mem.tail _ (mem_app_l (l1 := l1) l2 h)

theorem mem_app_r {α : Type} {b : α} (l2 : List α) : ∀ (l1 : List α), b ∈ l2 → b ∈ l1 ++ l2
  | [], h => h
  | _ :: l1, h => List.Mem.tail _ (mem_app_r l2 l1 h)

theorem mem_fm {α β : Type} (f : α → List β) {a : α} {b : β} : ∀ {l : List α}, a ∈ l → b ∈ f a → b ∈ l.flatMap f
  | _ :: l, List.Mem.head _, hb => by
    show b ∈ f a ++ l.flatMap f
    exact mem_app_l _ hb
  | x :: l, List.Mem.tail _ h, hb => by
    show b ∈ f x ++ l.flatMap f
    exact mem_app_r _ _ (mem_fm f h hb)

theorem mem_mp {α β : Type} (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → f a ∈ l.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_mp f h)

theorem mem_rngL : ∀ (n i : Nat), i < n → i ∈ ExpCoef.rngL n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    show i ∈ ExpCoef.rngL n ++ [n]
    cases MPIdent.le_cases (Nat.le_of_lt_succ h) with
    | inl e => rw [e]; exact mem_app_r _ _ (List.Mem.head _)
    | inr hl => exact mem_app_l _ (mem_rngL n i hl)

theorem mem_range' (n i : Nat) (h : i < n) : i ∈ List.range n := by
  rw [ExpCoef.range_eq]; exact mem_rngL n i h

theorem mem_pairs (N k l : Nat) (hk : k < N) (hl : l < N) : (k, l) ∈ pairs N :=
  mem_fm (fun i => (List.range N).map (fun j => (i, j))) (mem_range' N k hk)
    (mem_mp (fun j => (k, j)) (mem_range' N l hl))

theorem mem_uRe (G : GG) (k l : Nat) (hk : k < G.N) (hl : l < G.N) : uRe G.N k l ∈ G.all :=
  mem_app_l _ (mem_fm _ (mem_pairs G.N k l hk hl) (List.Mem.head _))

theorem mem_uIm (G : GG) (k l : Nat) (hk : k < G.N) (hl : l < G.N) : uIm G.N k l ∈ G.all :=
  mem_app_l _ (mem_fm _ (mem_pairs G.N k l hk hl) (List.Mem.tail _ (List.Mem.head _)))

/-! ## only the variables of the first link -/

theorem vl_scale {k : Nat} (c : Q) : ∀ p : MP, MPIdent.VarsLt k p → MPIdent.VarsLt k (mpScale c [] p)
  | [] => fun _ _ ht => nomatch ht
  | (d, n) :: r => fun hp t ht v hv => by
    cases ht with
    | head => exact hp (d, n) (List.Mem.head _) v hv
    | tail _ h' => exact vl_scale c r (fun t' ht' => hp t' (List.Mem.tail _ ht')) t h' v hv

theorem vl_sub {k : Nat} {p q : MP} (hp : MPIdent.VarsLt k p) (hq : MPIdent.VarsLt k q) :
    MPIdent.VarsLt k (mpSub p q) := MPIdent.vl_app hp (vl_scale _ q hq)

theorem vl_sumR {k : Nat} (f : Nat → MP) : ∀ n : Nat, (∀ m, m < n → MPIdent.VarsLt k (f m)) →
    MPIdent.VarsLt k (sumR f n)
  | 0, _ => fun _ ht => nomatch ht
  | n + 1, h => MPIdent.vl_app (vl_sumR f n (fun m hm => h m (Nat.lt_succ_of_lt hm))) (h n (Nat.lt_succ_self n))

/-- the variables of the first link are below 2 N² -/
theorem idx_lt (N i j : Nat) (hi : i < N) (hj : j < N) : 2 * (i * N + j) + 1 < 2 * N * N := by
  obtain ⟨d, hd⟩ := MPIdent.lt_ex i N hi
  obtain ⟨e, he⟩ := MPIdent.lt_ex j N hj
  show 2 * (i * N + j) + 1 + 1 ≤ 2 * N * N
  refine LibNatLe.le_of_eq_add (c := 2 * (d * N) + 2 * e) ?_
  have h2 : N * N = (i + d + 1) * N := by rw [← hd]
  calc 2 * N * N = 2 * ((i + d + 1) * N) := by rw [← h2]; lib_nat
    _ = 2 * (i * N) + 2 * (d * N) + 2 * N := by lib_nat
    _ = 2 * (i * N) + 2 * (d * N) + 2 * (j + e + 1) := by rw [← he]
    _ = 2 * (i * N + j) + 1 + 1 + (2 * (d * N) + 2 * e) := by lib_nat

theorem vl_var (N i j : Nat) (hi : i < N) (hj : j < N) :
    MPIdent.VarsLt (2 * N * N) (cmVar N 0 i j).1 ∧ MPIdent.VarsLt (2 * N * N) (cmVar N 0 i j).2 := by
  refine ⟨MPIdent.vl_V ?_, MPIdent.vl_V ?_⟩
  · show 0 + 2 * (i * N + j) < 2 * N * N
    rw [Nat.zero_add]; exact Nat.lt_of_succ_lt (idx_lt N i j hi hj)
  · show 0 + 2 * (i * N + j) + 1 < 2 * N * N
    rw [Nat.zero_add]; exact idx_lt N i j hi hj

theorem vl_UU (N k l : Nat) (hk : k < N) (hl : l < N) :
    MPIdent.VarsLt (2 * N * N) (UU N k l).1 ∧ MPIdent.VarsLt (2 * N * N) (UU N k l).2 := by
  refine ⟨vl_sumR _ N (fun m hm => ?_), vl_sumR _ N (fun m hm => ?_)⟩
  · show MPIdent.VarsLt _ (mpSub (mpMul (cmVar N 0 m k).1 (cmVar N 0 m l).1) (mpMul (mpNeg (cmVar N 0 m k).2) (cmVar N 0 m l).2))
    exact vl_sub (MPIdent.vl_mul (vl_var N m l hm hl).1 (vl_var N m k hm hk).1)
      (MPIdent.vl_mul (vl_var N m l hm hl).2 (vl_scale _ _ (vl_var N m k hm hk).2))
  · show MPIdent.VarsLt _ (mpAdd (mpMul (cmVar N 0 m k).1 (cmVar N 0 m l).2) (mpMul (mpNeg (cmVar N 0 m k).2) (cmVar N 0 m l).1))
    exact MPIdent.vl_app (MPIdent.vl_mul (vl_var N m l hm hl).2 (vl_var N m k hm hk).1)
      (MPIdent.vl_mul (vl_var N m l hm hl).1 (vl_scale _ _ (vl_var N m k hm hk).2))

theorem only_of_vl (N : Nat) (p : MP) (hp : MPIdent.VarsLt (2 * N * N) p) : OnlyX N p :=
  fun t ht v hv => HaarGenP.ble_of_le (hp t ht v hv)

theorem only_uRe (N k l : Nat) (hk : k < N) (hl : l < N) : OnlyX N (uRe N k l) :=
  only_of_vl N _ (vl_sub (vl_UU N k l hk hl).1 (MPIdent.vl_C _ _))

theorem only_uIm (N k l : Nat) (hk : k < N) (hl : l < N) : OnlyX N (uIm N k l) :=
  only_of_vl N _ (vl_UU N k l hk hl).2

/-! ## values at a link -/

theorem qStar_congr (X X' : CQ) (h : ∀ i j, X i j = X' i j) (i j : Nat) : qStar X i j = qStar X' i j := by
  show ((X j i).1, ratR.neg (X j i).2) = ((X' j i).1, ratR.neg (X' j i).2)
  rw [h j i]

theorem qMul_congr (N : Nat) (X X' Y Y' : CQ) (hX : ∀ i j, X i j = X' i j) (hY : ∀ i j, Y i j = Y' i j) (i j : Nat) :
    qMul N X Y i j = qMul N X' Y' i j := by
  show (sQ N (fun k => ratR.add (ratR.mul (X i k).1 (Y k j).1) (ratR.neg (ratR.mul (X i k).2 (Y k j).2))),
      sQ N (fun k => ratR.add (ratR.mul (X i k).1 (Y k j).2) (ratR.mul (X i k).2 (Y k j).1))) =
    (sQ N (fun k => ratR.add (ratR.mul (X' i k).1 (Y' k j).1) (ratR.neg (ratR.mul (X' i k).2 (Y' k j).2))),
      sQ N (fun k => ratR.add (ratR.mul (X' i k).1 (Y' k j).2) (ratR.mul (X' i k).2 (Y' k j).1)))
  rw [sQ_ext N (fun k => ratR.add (ratR.mul (X i k).1 (Y k j).1) (ratR.neg (ratR.mul (X i k).2 (Y k j).2)))
      (fun k => ratR.add (ratR.mul (X' i k).1 (Y' k j).1) (ratR.neg (ratR.mul (X' i k).2 (Y' k j).2)))
      (fun k => by rw [hX i k, hY k j]),
    sQ_ext N (fun k => ratR.add (ratR.mul (X i k).1 (Y k j).2) (ratR.mul (X i k).2 (Y k j).1))
      (fun k => ratR.add (ratR.mul (X' i k).1 (Y' k j).2) (ratR.mul (X' i k).2 (Y' k j).1))
      (fun k => by rw [hX i k, hY k j])]

/-- the first-link matrix shifted by o is the matrix at o -/
theorem ev_var_shift (ρ : Nat → Q) (N o i j : Nat) :
    evCM (fun v => ρ (v + o)) (cmVar N 0) i j = evCM ρ (cmVar N o) i j := by
  show (evP (fun v => ρ (v + o)) (mpV (0 + 2 * (i * N + j))), evP (fun v => ρ (v + o)) (mpV (0 + 2 * (i * N + j) + 1))) =
    (evP ρ (mpV (o + 2 * (i * N + j))), evP ρ (mpV (o + 2 * (i * N + j) + 1)))
  rw [evP_V, evP_V, evP_V, evP_V]
  show (ρ (0 + 2 * (i * N + j) + o), ρ (0 + 2 * (i * N + j) + 1 + o)) = (ρ (o + 2 * (i * N + j)), ρ (o + 2 * (i * N + j) + 1))
  generalize 2 * (i * N + j) = x
  have e1 : 0 + x + o = o + x := by lib_nat
  have e2 : 0 + x + 1 + o = o + x + 1 := by lib_nat
  rw [e1, e2]

theorem ev_UU (ρ : Nat → Q) (N o k l : Nat) :
    evCM (fun v => ρ (v + o)) (UU N) k l = qMul N (qStar (evCM ρ (cmVar N o))) (evCM ρ (cmVar N o)) k l :=
  (ev_cmMul _ N _ _ k l).trans (qMul_congr N _ _ _ _
    (fun i j => (ev_cmStar _ _ i j).trans (qStar_congr _ _ (fun a b => ev_var_shift ρ N o a b) i j))
    (fun i j => ev_var_shift ρ N o i j) k l)

/-- **Re(g*g − I)_kl at the link at o** -/
theorem ev_uRe (ρ : Nat → Q) (N o k l : Nat) :
    evP (fun v => ρ (v + o)) (uRe N k l) =
      ratR.add (qMul N (qStar (evCM ρ (cmVar N o))) (evCM ρ (cmVar N o)) k l).1 (ratR.neg (dl k l)) := by
  show evP (fun v => ρ (v + o)) (mpSub (UU N k l).1 (cmOne k l).1) = _
  rw [evP_sub]
  have e1 : evP (fun v => ρ (v + o)) (UU N k l).1 = (qMul N (qStar (evCM ρ (cmVar N o))) (evCM ρ (cmVar N o)) k l).1 :=
    congrArg Prod.fst (ev_UU ρ N o k l)
  have e2 : evP (fun v => ρ (v + o)) (cmOne k l).1 = dl k l := evP_C _ _
  rw [e1, e2]
  rfl

/-- **Im(g*g)_kl at the link at o** -/
theorem ev_uIm (ρ : Nat → Q) (N o k l : Nat) :
    evP (fun v => ρ (v + o)) (uIm N k l) = (qMul N (qStar (evCM ρ (cmVar N o))) (evCM ρ (cmVar N o)) k l).2 :=
  congrArg Prod.snd (ev_UU ρ N o k l)

end PlaqUnit

#print axioms PlaqUnit.mem_uRe
#print axioms PlaqUnit.mem_uIm
#print axioms PlaqUnit.idx_lt
#print axioms PlaqUnit.only_uRe
#print axioms PlaqUnit.only_uIm
#print axioms PlaqUnit.qMul_congr
#print axioms PlaqUnit.ev_uRe
#print axioms PlaqUnit.ev_uIm
