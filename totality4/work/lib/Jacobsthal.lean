/-
  lib/Jacobsthal.lean — T46 shared library, cycle 34: point count on a conic, Σ_x ((x² − a)/p) = −1.

  p = 2m + 3 prime, a ≠ 0, 𝔽_p = LibMod.znR (k m):
    prodL, sum_prodL, onehot_prodL     list of pairs and sums over it (= double sum), each pair once
    count_uv                           #{(u, v) : u v = a} = p − 1
    count_conic                        #{(x, y) : x² − y² = a} = p − 1      ((x, y) ↦ (x − y, x + y), 2 invertible)
    jacobsthal                         Σ_x ((x² − a)/p) = −1
  (Matched with point_count from cycle 33.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtCount
import lib.LinComb
import lib.Burnside
import lib.QuadExt
import DetNChain

namespace LibJac
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt

/-! ## List of pairs -/

section Pairs
variable {R : Type} (K : CSemi R) {A : Type} [DecidableEq A]

def prodL (l : List A) : List (A × A) := LibBurnside.join (l.map (fun x => l.map (fun y => (x, y))))

omit [DecidableEq A] in
theorem sum_prodL' (f : A × A → R) (l0 : List A) : ∀ ls : List A,
    sum K f (LibBurnside.join (ls.map (fun x => l0.map (fun y => (x, y))))) = sum K (fun x => sum K (fun y => f (x, y)) l0) ls
  | [] => rfl
  | a :: ls => by
    show sum K f (l0.map (fun y => (a, y)) ++ LibBurnside.join (ls.map (fun x => l0.map (fun y => (x, y))))) = _
    rw [sum_append, sum_prodL' f l0 ls, sum_map]; rfl

omit [DecidableEq A] in
theorem sum_prodL (f : A × A → R) (l : List A) :
    sum K f (prodL l) = sum K (fun x => sum K (fun y => f (x, y)) l) l := sum_prodL' K f l l

theorem indK_and (b c : Bool) : indK K (b && c) = K.mul (indK K b) (indK K c) := by
  cases b with
  | false => cases c with
    | false => show K.zero = K.mul K.zero K.zero; rw [K.zero_mul]
    | true => show K.zero = K.mul K.zero K.one; rw [K.zero_mul]
  | true => cases c with
    | false => show K.zero = K.mul K.one K.zero; rw [K.one_mul]
    | true => show K.one = K.mul K.one K.one; rw [K.one_mul]

theorem onehot_prodL (l : List A) (hall : ∀ z, OneHotK K l z) (z : A × A) : OneHotK K (prodL l) z := by
  unfold OneHotK
  rw [sum_prodL]
  have e : ∀ x y, indK K (decide ((x, y) = z)) = K.mul (indK K (decide (x = z.1))) (indK K (decide (y = z.2))) := by
    intro x y
    rw [← indK_and]
    congr 1
  rw [sum_ext K _ _ (fun x => sum_ext K _ _ (e x) l)]
  rw [sum_ext K _ _ (fun x => (mul_sum K _ _ l).symm)]
  rw [sum_ext K _ _ (fun x => by
    show K.mul (indK K (decide (x = z.1))) (sum K (fun y => indK K (decide (y = z.2))) l) = indK K (decide (x = z.1))
    have := hall z.2; unfold OneHotK at this; rw [this, mul_one' K])]
  exact hall z.1

end Pairs

/-! ## Counting -/

variable (m : Nat) (hp : Prime1 (k m))
include hp

omit hp in
theorem one_minus (b : Bool) : indK ZK (!b) = ZK.add 1 (ZK.mul (-1) (indK ZK b)) := by
  cases b <;> rfl

omit hp in
theorem len_allZN : (allZN m).length = k m + 1 := by
  unfold allZN
  generalize k m + 1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((rng n ++ [n]).map _).length = n + 1
    rw [LibSum.map_app]
    show ((rng n).map _ ++ [_]).length = n + 1
    rw [DetN.len_app', ih]; rfl

/-- #{(u, v) : u v = a} = p − 1 (a ≠ 0). -/
theorem count_uv (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) :
    sum ZK (fun u => sum ZK (fun v => indK ZK (decide ((znR (k m)).mul u v = a))) (allZN m)) (allZN m)
      = Int.ofNat (k m) := by
  let F := znR (k m)
  have inner : ∀ u, sum ZK (fun v => indK ZK (decide (F.mul u v = a))) (allZN m) = indK ZK (!decide (u = F.zero)) := by
    intro u
    by_cases hu : u = F.zero
    · rw [decide_eq_true hu]
      have : ∀ v, indK ZK (decide (F.mul u v = a)) = ZK.zero := by
        intro v; rw [decide_eq_false (fun h => ha (by rw [← h, hu]; exact zero_mul' F v))]; rfl
      rw [sum_ext ZK _ _ this, sum_zero]; rfl
    · obtain ⟨ui, hui⟩ := zp_inv (k m) hp u hu
      rw [decide_eq_false hu]
      have : ∀ v, indK ZK (decide (F.mul u v = a)) = indK ZK (decide (v = F.mul ui a)) := by
        intro v
        rw [LibGS.decide_congr (p := F.mul u v = a) (q := v = F.mul ui a)
          (fun h => by rw [← h, ← F.mul_assoc, F.mul_comm ui u, hui, F.one_mul])
          (fun h => by rw [h, ← F.mul_assoc, hui, F.one_mul])]
      rw [sum_ext ZK _ _ this, cnt_eq]; rfl
  rw [sum_ext ZK _ _ inner, sum_ext ZK _ _ (fun u => one_minus (decide (u = F.zero)))]
  rw [sum_add, ← mul_sum, cnt_eq]
  have h1 : sum ZK (fun _ => (1 : Int)) (allZN m) = Int.ofNat (allZN m).length := by
    generalize allZN m = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (1 : Int) + sum ZK (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
      rw [ih]; show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int
  rw [h1, len_allZN m]
  show Int.ofNat (k m + 1) + -1 * 1 = Int.ofNat (k m)
  show Int.ofNat (k m) + 1 + -1 * 1 = Int.ofNat (k m)
  lib_int

/-- #{(x, y) : y² = x² − a} = p − 1. -/
theorem count_conic (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) :
    sum ZK (fun x => sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = sub (znR (k m)) ((znR (k m)).mul x x) a))) (allZN m)) (allZN m)
      = Int.ofNat (k m) := by
  let F := znR (k m)
  obtain ⟨h2, hh⟩ := zp_inv (k m) hp (F.add F.one F.one) (two_ne m)
  -- σ (x, y) = (x − y, x + y),  τ (u, v) = (h(u + v), h(v − u)),  h = 2⁻¹
  let σ : ZN (k m) × ZN (k m) → ZN (k m) × ZN (k m) := fun q => (sub F q.1 q.2, F.add q.1 q.2)
  let τ : ZN (k m) × ZN (k m) → ZN (k m) × ZN (k m) := fun q => (F.mul h2 (F.add q.1 q.2), F.mul h2 (sub F q.2 q.1))
  have hst : ∀ q, σ (τ q) = q := by
    intro q
    apply LibQuad.pext
    · show sub F (F.mul h2 (F.add q.1 q.2)) (F.mul h2 (sub F q.2 q.1)) = q.1
      lib_lc F [hh] [q.1]
    · show F.add (F.mul h2 (F.add q.1 q.2)) (F.mul h2 (sub F q.2 q.1)) = q.2
      lib_lc F [hh] [q.2]
  have hts : ∀ q, τ (σ q) = q := by
    intro q
    apply LibQuad.pext
    · show F.mul h2 (F.add (sub F q.1 q.2) (F.add q.1 q.2)) = q.1
      lib_lc F [hh] [q.1]
    · show F.mul h2 (sub F (F.add q.1 q.2) (sub F q.1 q.2)) = q.2
      lib_lc F [hh] [q.2]
  let g : ZN (k m) × ZN (k m) → Int := fun q => indK ZK (decide (F.mul q.2 q.2 = sub F (F.mul q.1 q.1) a))
  let f : ZN (k m) × ZN (k m) → Int := fun q => indK ZK (decide (F.mul q.1 q.2 = a))
  have hall := onehot_prodL ZK (allZN m) (onehot_allZN m ZK)
  have pt : ∀ q, g q = f (σ q) := by
    intro q
    show indK ZK (decide (F.mul q.2 q.2 = sub F (F.mul q.1 q.1) a))
      = indK ZK (decide (F.mul (sub F q.1 q.2) (F.add q.1 q.2) = a))
    rw [LibGS.decide_congr (p := F.mul q.2 q.2 = sub F (F.mul q.1 q.1) a) (q := F.mul (sub F q.1 q.2) (F.add q.1 q.2) = a)
      (fun h => by lib_lc F [h] [F.neg F.one]) (fun h => by lib_lc F [h] [F.neg F.one])]
  calc sum ZK (fun x => sum ZK (fun y => indK ZK (decide (F.mul y y = sub F (F.mul x x) a))) (allZN m)) (allZN m)
      = sum ZK g (prodL (allZN m)) := (sum_prodL ZK g (allZN m)).symm
    _ = sum ZK (fun q => f (σ q)) (prodL (allZN m)) := sum_ext ZK _ _ pt _
    _ = sum ZK f (prodL (allZN m)) := reindex_bij ZK _ hall σ τ hst hts f
    _ = sum ZK (fun u => sum ZK (fun v => indK ZK (decide (F.mul u v = a))) (allZN m)) (allZN m) := sum_prodL ZK f _
    _ = Int.ofNat (k m) := count_uv m hp a ha

/-- **Jacobsthal.** a ≠ 0 ⇒ Σ_x ((x² − a)/p) = −1. -/
theorem jacobsthal (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) :
    sum ZK (fun x => leg m (sub (znR (k m)) ((znR (k m)).mul x x) a)) (allZN m) = -1 := by
  have e := point_count m hp (fun x => sub (znR (k m)) ((znR (k m)).mul x x) a)
  rw [count_conic m hp a ha, len_allZN m] at e
  let S := sum ZK (fun x => leg m (sub (znR (k m)) ((znR (k m)).mul x x) a)) (allZN m)
  have e' : Int.ofNat (k m) = Int.ofNat (k m) + 1 + S := e
  calc S = (Int.ofNat (k m) + 1 + S) - Int.ofNat (k m) - 1 := by lib_int
    _ = Int.ofNat (k m) - Int.ofNat (k m) - 1 := by rw [← e']
    _ = -1 := by lib_int

end LibJac

#print axioms LibJac.onehot_prodL
#print axioms LibJac.count_uv
#print axioms LibJac.count_conic
#print axioms LibJac.jacobsthal

#print axioms LibJac.sum_prodL'
#print axioms LibJac.sum_prodL
#print axioms LibJac.indK_and
#print axioms LibJac.one_minus
#print axioms LibJac.len_allZN
