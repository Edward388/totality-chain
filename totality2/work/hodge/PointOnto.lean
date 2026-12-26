/-
  hodge/PointOnto.lean — HODGE cell HB-0: the onto clause for the point variety. Let p be a list of Cauchy
  complex numbers with a nonzero coordinate. If z is a point of the variety cut out by ptEqs eqs p (all minors
  p_b z_a - p_a z_b tend to 0, and z has a nonzero coordinate), then the lines of z and p make an angle at most e
  for every e > 0 (AngleLe z p e).
  The angle sum at index n is the sum of the squared moduli of the minors (swap_norm); each tends to 0 (EqC of the
  minor); one index N serves all pairs (unif); the double sum is at most k (k C) when every term is at most C
  (fold_bd); |z|^2 |p|^2 is at least rz^2 rp^2 from the nonzero coordinates; C is chosen as (e rz rp / (k + 1))^2.
    len_map, nth_map, mem_app_l, mem_app_r, mem_row, mem_allM, minor_mem   list facts
    swap_norm               |z_a p_b - z_b p_a|^2 = |minor (a, b) at z|^2
    term_small              the minor term tends to 0
    unif                    one index for finitely many limits
    fold_bd                 a fold of terms each at most C is at most (length) C
    lb, step_in             lower bound of the squared length, one step of the inner fold
    inv_pick, angle_at      a positive inverse of L + 1, the inequality at one index
    r_add, r_mul, r_neg, r_zero  the ring operations of ratR are the rational operations
    sqS                     the sum of squared moduli at index n (kept as a definition: passing the sum itself
                            as an explicit argument made elaboration loop)
    conv_S, conv_key, lb_at, key_at, to_angle2, bridge2  the steps of angle_at
    fold_total, bridge      the double sum bound, AngleLeN with the list length given by an equation
    final_ineq              the arithmetic of the last step
    onto_pt                 the statement
  Lean 4 core plus hodge/PointPtX, hodge/PointShell, hodge/AlgSplit, hodge/QAbs, hodge/CauchyOps, hodge/UpPick, ns/LatticeSum,
  ns/RatModel. Proofs by hand.
-/
import hodge.PointPtX
import hodge.PointShell
import hodge.AlgSplit
import hodge.QAbs
import hodge.CauchyOps
import hodge.UpPick
import ns.LatticeSum
import ns.RatModel

namespace PointOnto
open Open.HodgeF LibRat Open.RQ LibRing PointEqs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem nth_map (n : Nat) : ∀ (z : List CR) (i : Nat), nthD (z.map (fun c => c n)) i gzero = nthC z i n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => nth_map n cs i

theorem mem_app_l {α : Type} {x : α} : ∀ {l1 : List α} (l2 : List α), x ∈ l1 → x ∈ l1 ++ l2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: _, l2, List.Mem.tail _ h => List.Mem.tail _ (mem_app_l l2 h)

theorem mem_app_r {α : Type} {x : α} (l2 : List α) : ∀ (l1 : List α), x ∈ l2 → x ∈ l1 ++ l2
  | [], h => h
  | _ :: l1, h => List.Mem.tail _ (mem_app_r l2 l1 h)

theorem mem_row (p : List CR) (a b : Nat) : ∀ J, b < J → minor p a b ∈ rowM p a J
  | 0, h => absurd h (Nat.not_lt_zero b)
  | J + 1, h =>
    match Nat.lt_or_ge b J with
    | Or.inl l => List.Mem.tail _ (mem_row p a b J l)
    | Or.inr g => by
      have e : b = J := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [e]
      exact List.Mem.head _

theorem mem_allM (p : List CR) (a b : Nat) (hb : b < p.length) : ∀ I, a < I → minor p a b ∈ allM p I
  | 0, h => absurd h (Nat.not_lt_zero a)
  | I + 1, h =>
    match Nat.lt_or_ge a I with
    | Or.inl l => mem_app_r _ (rowM p I p.length) (mem_allM p a b hb I l)
    | Or.inr g => by
      have e : a = I := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e]
      exact mem_app_l _ (mem_row p a b p.length hb)

theorem minor_mem (eqs : List CPoly) (p : List CR) (a b : Nat) (ha : a < p.length) (hb : b < p.length) :
    minor p a b ∈ ptEqs eqs p :=
  mem_app_r _ eqs (mem_allM p a b hb p.length ha)

/-- **The angle term is the squared modulus of the minor.** -/
theorem swap_norm (x q y r : GQ) :
    gnorm2 (gsub (gmul x q) (gmul y r)) = gnorm2 (gsub (gadd (gadd gzero (gmul q x)) (gmul (gneg r) y)) gzero) := by
  have e1 : A (A (M x.1 q.1) (N (M x.2 q.2))) (N (A (M y.1 r.1) (N (M y.2 r.2))))
      = A (A (A ratR.zero (A (M q.1 x.1) (N (M q.2 x.2)))) (A (M (N r.1) y.1) (N (M (N r.2) y.2)))) (N ratR.zero) := by
    lib_ring
  have e2 : A (A (M x.1 q.2) (M x.2 q.1)) (N (A (M y.1 r.2) (M y.2 r.1)))
      = A (A (A ratR.zero (A (M q.1 x.2) (M q.2 x.1))) (A (M (N r.1) y.2) (M (N r.2) y.1))) (N ratR.zero) := by
    lib_ring
  have e : gsub (gmul x q) (gmul y r) = gsub (gadd (gadd gzero (gmul q x)) (gmul (gneg r) y)) gzero := by
    show (A (A (M x.1 q.1) (N (M x.2 q.2))) (N (A (M y.1 r.1) (N (M y.2 r.2)))),
        A (A (M x.1 q.2) (M x.2 q.1)) (N (A (M y.1 r.2) (M y.2 r.1))))
      = (A (A (A ratR.zero (A (M q.1 x.1) (N (M q.2 x.2)))) (A (M (N r.1) y.1) (N (M (N r.2) y.2)))) (N ratR.zero),
        A (A (A ratR.zero (A (M q.1 x.2) (M q.2 x.1))) (A (M (N r.1) y.2) (M (N r.2) y.1))) (N ratR.zero))
    rw [e1, e2]
  rw [e]

/-- The angle term at index n for the pair (a, b). -/
def Tn (z p : List CR) (n a b : Nat) : Q :=
  gnorm2 (gsub (gmul (nthD (z.map (fun c => c n)) a gzero) (nthD (p.map (fun c => c n)) b gzero))
    (gmul (nthD (z.map (fun c => c n)) b gzero) (nthD (p.map (fun c => c n)) a gzero)))

/-- **The angle term equals the squared modulus of the minor at z.** -/
theorem tn_eq (z p : List CR) (hl : p.length = z.length) (n a b : Nat) (ha : a < z.length) (hb : b < z.length) :
    Tn z p n a b = gnorm2 (gsub (evalC (minor p a b) z n) gzero) := by
  show gnorm2 (gsub (gmul (nthD (z.map (fun c => c n)) a gzero) (nthD (p.map (fun c => c n)) b gzero))
    (gmul (nthD (z.map (fun c => c n)) b gzero) (nthD (p.map (fun c => c n)) a gzero)))
    = gnorm2 (gsub (gadd (gadd gzero (gmul (nthC p b n) (gmono (unitE p.length a) (z.map (fun c => c n)))))
      (gmul (gneg (nthC p a n)) (gmono (unitE p.length b) (z.map (fun c => c n))))) gzero)
  rw [hl, PointPtX.gmono_unit n z a ha, PointPtX.gmono_unit n z b hb, nth_map, nth_map, nth_map, nth_map]
  exact swap_norm _ _ _ _

/-- **The minor term tends to 0.** -/
theorem term_small {d : Nat} (eqs : List CPoly) (p z : List CR) (hl : p.length = z.length) (hz : PtX d (ptEqs eqs p) z)
    (a b : Nat) (ha : a < z.length) (hb : b < z.length) (η : Q) (hη : PosQ η) :
    ∃ K, ∀ n, K ≤ n → leQ (Tn z p n a b) (mulQ (addQ zeroQ η) (addQ zeroQ η)) := by
  have hm := hz.2.2.2 (minor p a b) (minor_mem eqs p a b (Nat.lt_of_lt_of_le ha (Nat.le_of_eq hl.symm)) (Nat.lt_of_lt_of_le hb (Nat.le_of_eq hl.symm)))
  obtain ⟨K, hK⟩ := hm η hη
  refine ⟨K, fun n hn => ?_⟩
  rw [tn_eq z p hl n a b ha hb]
  exact hK n hn

/-- **One index for finitely many limits.** -/
theorem unif (P : Nat → Nat → Prop) : ∀ l : List Nat, (∀ x, x ∈ l → ∃ K, ∀ n, K ≤ n → P x n) →
    ∃ K, ∀ n, K ≤ n → ∀ x, x ∈ l → P x n
  | [], _ => ⟨0, fun _ _ _ h => nomatch h⟩
  | x :: l, h => by
    obtain ⟨K1, h1⟩ := h x (List.Mem.head _)
    obtain ⟨K2, h2⟩ := unif P l (fun y hy => h y (List.Mem.tail _ hy))
    refine ⟨K1 + K2, fun n hn y hy => ?_⟩
    cases hy with
    | head _ => exact h1 n (Nat.le_trans (Nat.le_add_right K1 K2) hn)
    | tail _ h3 => exact h2 n (Nat.le_trans (Nat.le_add_left K2 K1) hn) y h3

/-- **A fold of steps each adding at most C adds at most (length) C.** -/
theorem fold_bd (F : Q → Nat → Q) (C : Q) : ∀ (l : List Nat) (s : Q),
    (∀ s x, x ∈ l → ratPos.nn (A (A s C) (N (F s x)))) →
    ratPos.nn (A (A s (M (castN ratR l.length) C)) (N (l.foldl F s)))
  | [], s, _ => ShiftSum.nn_eq _ ratR.zero (by show A (A s (M ratR.zero C)) (N s) = ratR.zero; lib_ring) ratPos.nn_zero
  | x :: l, s, h => by
    have ih := fold_bd F C l (F s x) (fun s' y hy => h s' y (List.Mem.tail _ hy))
    have hx := h s x (List.Mem.head _)
    show ratPos.nn (A (A s (M (A ratR.one (castN ratR l.length)) C)) (N (l.foldl F (F s x))))
    generalize l.foldl F (F s x) = G at ih ⊢
    generalize F s x = Y at ih hx ⊢
    generalize castN ratR l.length = k at ih ⊢
    exact ShiftSum.nn_eq _ (A (A (A Y (M k C)) (N G)) (A (A s C) (N Y))) (by lib_ring) (ratPos.nn_add _ _ ih hx)

/-- **The arithmetic of the last step.** -/
theorem final_ineq (S Sz Sp e η0 rz rp k i : Q) (he : ratPos.nn e) (hη0 : ratPos.nn η0) (hk : ratPos.nn k)
    (hz : ratPos.nn (A Sz (N (M rz rz)))) (hp : ratPos.nn (A Sp (N (M rp rp))))
    (hc : M (A ratR.one k) i = ratR.one)
    (hS : ratPos.nn (A (A ratR.zero (M k (M k (M (A ratR.zero (M (M (M e rz) rp) i))
      (A ratR.zero (M (M (M e rz) rp) i)))))) (N S))) :
    ratPos.nn (A (M (M (A e η0) (A e η0)) (M Sz Sp)) (N S)) := by
  have h1 : M (M (M e rz) rp) (M (M e rz) rp)
      = M (M (M (M e rz) rp) (M (M e rz) rp)) (M (M (A ratR.one k) i) (M (A ratR.one k) i)) := by
    rw [hc]; lib_ring
  have nE : ratPos.nn (M (M (M (M e rz) rp) (M (M e rz) rp)) (M (M i i) (A ratR.one (A k k)))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_mul _ _ (ratPos.nn_sq _)
      (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_add _ _ hk hk)))
  have h2 : ratPos.nn (A (M (M (M e rz) rp) (M (M e rz) rp))
      (N (M k (M k (M (A ratR.zero (M (M (M e rz) rp) i)) (A ratR.zero (M (M (M e rz) rp) i))))))) := by
    rw [h1]
    exact ShiftSum.nn_eq _ _ (by lib_ring) nE
  have hSz : ratPos.nn Sz := ShiftSum.nn_eq _ (A (A Sz (N (M rz rz))) (M rz rz)) (by lib_ring)
    (ratPos.nn_add _ _ hz (ratPos.nn_sq _))
  have hSp : ratPos.nn Sp := ShiftSum.nn_eq _ (A (A Sp (N (M rp rp))) (M rp rp)) (by lib_ring)
    (ratPos.nn_add _ _ hp (ratPos.nn_sq _))
  have h3 : ratPos.nn (A (M (M η0 (A (A e e) η0)) (M Sz Sp))
      (M (M e e) (A (M (A Sz (N (M rz rz))) Sp) (M (M rz rz) (A Sp (N (M rp rp))))))) :=
    ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hη0 (ratPos.nn_add _ _ (ratPos.nn_add _ _ he he) hη0))
      (ratPos.nn_mul _ _ hSz hSp))
      (ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hz hSp)
        (ratPos.nn_mul _ _ (ratPos.nn_sq _) hp)))
  exact ShiftSum.nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hS h2) h3)

/-- **The squared length is at least the square of a lower bound of one coordinate.** -/
theorem lb (l : List GQ) (g r : Q) (hg : g ∈ l.map gnorm2) (hle : leQ (M r r) g) :
    ratPos.nn (A (sumQL (l.map gnorm2)) (N (M r r))) := by
  have gz := PointShell.fold_ge (l.map gnorm2) zeroQ (PointShell.all_nn _) g hg
  have lz := QLe.nn_sub_of_le hle
  show ratPos.nn (A ((l.map gnorm2).foldl addQ zeroQ) (N (M r r)))
  generalize (l.map gnorm2).foldl addQ zeroQ = F at gz ⊢
  exact ShiftSum.nn_eq _ (A (A F (N (A ratR.zero g))) (A g (N (M r r)))) (by lib_ring) (ratPos.nn_add _ _ gz lz)

/-- **One step of the inner fold adds at most C.** -/
theorem step_in (s T C : Q) (h : leQ T C) : ratPos.nn (A (A s C) (N (addQ s T))) :=
  ShiftSum.nn_eq _ (A C (N T)) (by show A (A s C) (N (A s T)) = A C (N T); lib_ring) (QLe.nn_sub_of_le h)

/-- **A positive inverse of L + 1.** -/
theorem inv_pick (L : Nat) : ∃ i, M (A ratR.one (castN ratR L)) i = ratR.one ∧ ratPos.nn i ∧ PosQ i := by
  have hc : M (A ratR.one (castN ratR L)) (LatticeSum.iv ratR invQ (L + 1)) = ratR.one :=
    LatticeSum.iv_mul ratR RatModel.ratOrd invQ (fun y hy => mul_invQ y hy) CauchyOps.one_ne L
  have hi : ratPos.nn (LatticeSum.iv ratR invQ (L + 1)) :=
    LatticeSum.iv_nn ratR RatModel.ratOrd invQ (fun y hy => mul_invQ y hy) CauchyOps.one_ne L
  generalize LatticeSum.iv ratR invQ (L + 1) = i at hc hi
  generalize castN ratR L = k at hc
  have hine : i ≠ ratR.zero := fun h0 => CauchyOps.one_ne (by
    rw [← hc, h0]
    lib_ring)
  exact ⟨i, hc, hi, QAbs.pos_of i hi hine⟩

/-- The ring operations of ratR are the rational operations (definitional). -/
theorem r_add : ratR.add = addQ := rfl
theorem r_mul : ratR.mul = mulQ := rfl
theorem r_neg : ratR.neg = negQ := rfl
theorem r_zero : ratR.zero = zeroQ := rfl

/-- **The double sum of the angle terms is at most k (k C).** -/
theorem fold_total (z p : List CR) (n : Nat) (C : Q)
    (hall : ∀ a, a ∈ (List.range z.length) → ∀ b, b ∈ (List.range z.length) → leQ (Tn z p n a b) C) :
    ratPos.nn (A (A zeroQ (M (castN ratR (List.range z.length).length)
      (M (castN ratR (List.range z.length).length) C))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ))) :=
  fold_bd (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s)
    (M (castN ratR (List.range z.length).length) C)
    (List.range z.length) zeroQ (fun s a ha => fold_bd (fun s' b => addQ s' (Tn z p n a b))
      C (List.range z.length) s (fun s' b hb => step_in s' (Tn z p n a b) C (hall a ha b hb)))

/-- **AngleLeN with the length of the list given by an equation.** -/
theorem bridge (zz pp : List GQ) (f : Q) (m : Nat) (hm : zz.length = m)
    (h : leQ ((List.range m).foldl (fun s a => (List.range m).foldl (fun s' b =>
      addQ s' (gnorm2 (gsub (gmul (nthD zz a gzero) (nthD pp b gzero)) (gmul (nthD zz b gzero) (nthD pp a gzero))))) s) zeroQ)
      (mulQ (mulQ f f) (mulQ (sumQL (zz.map gnorm2)) (sumQL (pp.map gnorm2))))) :
    AngleLeN zz pp f := by
  subst hm
  exact h

/-- Step 1: the bound of fold_total in the ring form of final_ineq (generic). -/
theorem conv_S (k X S : Q) (h : ratPos.nn (A (A zeroQ (M k (M k (mulQ (addQ zeroQ X) (addQ zeroQ X))))) (N S))) :
    ratPos.nn (A (A ratR.zero (M k (M k (M (A ratR.zero X) (A ratR.zero X))))) (N S)) := by
  rw [r_add, r_mul, r_neg, r_zero]
  rw [r_add, r_mul, r_neg] at h
  exact h

/-- Step 2: the conclusion of final_ineq as an order statement (generic). -/
theorem conv_key (e η0 Sz Sp S : Q) (h : ratPos.nn (A (M (M (A e η0) (A e η0)) (M Sz Sp)) (N S))) :
    leQ S (mulQ (mulQ (addQ e η0) (addQ e η0)) (mulQ Sz Sp)) := by
  rw [r_add, r_mul, r_neg] at h
  exact QLe.le_of_nn_sub h

/-- The sum of the squared moduli of the coordinates at index n. -/
def sqS (z : List CR) (n : Nat) : Q := sumQL ((z.map (fun c => c n)).map gnorm2)

/-- Step 3: the lower bound of the sum of squared moduli at one index. -/
theorem lb_at (z : List CR) (n : Nat) (cz : CR) (rz : Q) (hcz : cz ∈ z) (hlz : leQ (M rz rz) (gnorm2 (cz n))) :
    ratPos.nn (A (sqS z n) (N (M rz rz))) := by
  unfold sqS
  exact lb (z.map (fun c => c n)) (gnorm2 (cz n)) rz (PointShell.mem_g n hcz) hlz

/-- Step 4: final_ineq at one index. -/
theorem key_at (z p : List CR) (n : Nat) (e η0 rz rp i : Q)
    (he : PosQ e) (hη0 : PosQ η0) (hc : M (A ratR.one (castN ratR (List.range z.length).length)) i = ratR.one)
    (hz2 : ratPos.nn (A (sqS z n) (N (M rz rz)))) (hp2 : ratPos.nn (A (sqS p n) (N (M rp rp))))
    (hS : ratPos.nn (A (A ratR.zero (M (castN ratR (List.range z.length).length) (M (castN ratR (List.range z.length).length) (M (A ratR.zero (M (M (M e rz) rp) i)) (A ratR.zero (M (M (M e rz) rp) i)))))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ)))) :
    ratPos.nn (A (M (M (A e η0) (A e η0)) (M (sqS z n) (sqS p n))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ))) :=
  final_ineq ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ) (sqS z n) (sqS p n) e η0 rz rp (castN ratR (List.range z.length).length) i
    (TriangPt0.nn_of_pos e he) (TriangPt0.nn_of_pos η0 hη0) (RatModel.nn_cast ratR RatModel.ratCone (List.range z.length).length) hz2 hp2 hc hS

/-- AngleLeN written with Tn over the mapped list (definitional). -/
theorem to_angle2 (z p : List CR) (n : Nat) (f : Q)
    (h : leQ ((List.range (z.map (fun c => c n)).length).foldl (fun s a => (List.range (z.map (fun c => c n)).length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ)
      (mulQ (mulQ f f) (mulQ (sumQL ((z.map (fun c => c n)).map gnorm2)) (sumQL ((p.map (fun c => c n)).map gnorm2))))) :
    AngleLeN (z.map (fun c => c n)) (p.map (fun c => c n)) f := h

/-- Step 5: AngleLeN from the bound written with sqS. -/
theorem bridge2 (z p : List CR) (n : Nat) (f : Q)
    (h : leQ ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ) (mulQ (mulQ f f) (mulQ (sqS z n) (sqS p n)))) :
    AngleLeN (z.map (fun c => c n)) (p.map (fun c => c n)) f := by
  unfold sqS at h
  have hm : (z.map (fun c => c n)).length = z.length := len_map _ z
  rw [← hm] at h
  exact to_angle2 z p n f h

/-- **The angle inequality at one index.** -/
theorem angle_at (z p : List CR) (n : Nat) (e η0 rz rp i : Q) (cz cp : CR) (hcz : cz ∈ z) (hcp : cp ∈ p)
    (he : PosQ e) (hη0 : PosQ η0) (hc : M (A ratR.one (castN ratR (List.range z.length).length)) i = ratR.one)
    (hlz : leQ (M rz rz) (gnorm2 (cz n))) (hlp : leQ (M rp rp) (gnorm2 (cp n)))
    (hall : ∀ a, a ∈ (List.range z.length) → ∀ b, b ∈ (List.range z.length) → leQ (Tn z p n a b) (mulQ (addQ zeroQ (M (M (M e rz) rp) i)) (addQ zeroQ (M (M (M e rz) rp) i)))) :
    AngleLeN (z.map (fun c => c n)) (p.map (fun c => c n)) (addQ e η0) := by
  have h1 : ratPos.nn (A (A zeroQ (M (castN ratR (List.range z.length).length) (M (castN ratR (List.range z.length).length) (mulQ (addQ zeroQ (M (M (M e rz) rp) i)) (addQ zeroQ (M (M (M e rz) rp) i)))))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ))) := fold_total z p n (mulQ (addQ zeroQ (M (M (M e rz) rp) i)) (addQ zeroQ (M (M (M e rz) rp) i))) hall
  have h2 : ratPos.nn (A (A ratR.zero (M (castN ratR (List.range z.length).length) (M (castN ratR (List.range z.length).length) (M (A ratR.zero (M (M (M e rz) rp) i)) (A ratR.zero (M (M (M e rz) rp) i)))))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ))) :=
    conv_S (castN ratR (List.range z.length).length) (M (M (M e rz) rp) i) ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ) h1
  have h3 : ratPos.nn (A (sqS z n) (N (M rz rz))) := lb_at z n cz rz hcz hlz
  have h4 : ratPos.nn (A (sqS p n) (N (M rp rp))) := lb_at p n cp rp hcp hlp
  have h5 : ratPos.nn (A (M (M (A e η0) (A e η0)) (M (sqS z n) (sqS p n))) (N ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ))) :=
    key_at z p n e η0 rz rp i he hη0 hc h3 h4 h2
  have h6 : leQ ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ) (mulQ (mulQ (addQ e η0) (addQ e η0)) (mulQ (sqS z n) (sqS p n))) :=
    conv_key e η0 (sqS z n) (sqS p n) ((List.range z.length).foldl (fun s a => (List.range z.length).foldl (fun s' b => addQ s' (Tn z p n a b)) s) zeroQ) h5
  exact bridge2 z p n (addQ e η0) h6

/-- **The onto clause: a point of the point variety makes angle at most e with p.** -/
theorem onto_pt (d : Nat) (eqs : List CPoly) (p : List CR) (cp : CR) (hcp : cp ∈ p) (hnp : NeZeroC cp)
    (z : List CR) (hz : PtX d (ptEqs eqs p) z) (hl : p.length = z.length) (e : Q) (he : PosQ e) :
    AngleLe z p e := by
  intro η0 hη0
  obtain ⟨cz, hcz, hnz⟩ := hz.2.2.1
  obtain ⟨rz, hrz, Kz, hKz⟩ := hnz
  obtain ⟨rp, hrp, Kp, hKp⟩ := hnp
  obtain ⟨i, hc, _, hipos⟩ := inv_pick (List.range z.length).length
  have hηpos : PosQ (M (M (M e rz) rp) i) :=
    UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ (UpPick.pos_mul2 _ _ he hrz) hrp) hipos
  obtain ⟨Ka, hKa⟩ := unif (fun a n => ∀ b, b ∈ (List.range z.length) → leQ (Tn z p n a b) (mulQ (addQ zeroQ (M (M (M e rz) rp) i)) (addQ zeroQ (M (M (M e rz) rp) i))))
    (List.range z.length) (fun a ha => unif (fun b n => leQ (Tn z p n a b) (mulQ (addQ zeroQ (M (M (M e rz) rp) i)) (addQ zeroQ (M (M (M e rz) rp) i)))) (List.range z.length) (fun b hb =>
      term_small eqs p z hl hz a b (AlgSplit.mem_range _ a ha) (AlgSplit.mem_range _ b hb) _ hηpos))
  refine ⟨Ka + Kz + Kp, fun n hn => ?_⟩
  have hna : Ka ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right Ka Kz) (Nat.le_add_right _ Kp)) hn
  have hnz : Kz ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left Kz Ka) (Nat.le_add_right _ Kp)) hn
  have hnp : Kp ≤ n := Nat.le_trans (Nat.le_add_left Kp (Ka + Kz)) hn
  exact angle_at z p n e η0 rz rp i cz cp hcz hcp he hη0 hc (hKz n hnz) (hKp n hnp) (hKa n hna)

end PointOnto

#print axioms PointOnto.len_map
#print axioms PointOnto.nth_map
#print axioms PointOnto.mem_app_l
#print axioms PointOnto.mem_app_r
#print axioms PointOnto.mem_row
#print axioms PointOnto.mem_allM
#print axioms PointOnto.minor_mem
#print axioms PointOnto.swap_norm
#print axioms PointOnto.tn_eq
#print axioms PointOnto.term_small
#print axioms PointOnto.unif
#print axioms PointOnto.fold_bd
#print axioms PointOnto.final_ineq
#print axioms PointOnto.lb
#print axioms PointOnto.step_in
#print axioms PointOnto.inv_pick
#print axioms PointOnto.fold_total
#print axioms PointOnto.bridge
#print axioms PointOnto.r_add
#print axioms PointOnto.r_mul
#print axioms PointOnto.r_neg
#print axioms PointOnto.r_zero
#print axioms PointOnto.conv_S
#print axioms PointOnto.conv_key
#print axioms PointOnto.Tn
#print axioms PointOnto.sqS
#print axioms PointOnto.lb_at
#print axioms PointOnto.key_at
#print axioms PointOnto.to_angle2
#print axioms PointOnto.bridge2
#print axioms PointOnto.angle_at
#print axioms PointOnto.onto_pt
