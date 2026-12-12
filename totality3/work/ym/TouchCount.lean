/-
  ym/TouchCount — T45, G11 step 3a: the number of plaquettes touching p ∪ q is at most 2·8d on Z^d.
    nzb_add_eq    nzb (a + b) = nzb a || nzb b
    touch_zadd    touch r (p + q) = touch r p || touch r q
    cnt_or        #(f ∨ g) ≤ #f + #g
    sc_le         cnt (touch · (p + q)) ≤ 8d + 8d   (ZdDegree.deg_Zd twice)
  Lean 4 core only, no axioms.
-/
import ym.ZdDegree

namespace TouchCount

open YMChain Closure Factor GKS Indep InjCount ZdLinks Degree ZdDegree

theorem nzb_add_eq : ∀ a b : Nat, nzb (a + b) = (nzb a || nzb b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | _ + 1, _ + 1 => rfl

theorem or_false' (b : Bool) : (b || false) = b := by cases b <;> rfl

theorem touch_zadd : ∀ r p q : List Nat, touch r (zadd p q) = (touch r p || touch r q)
  | [], _, _ => rfl
  | _ :: _, [], q => by show touch _ q = (false || touch _ q); rfl
  | a :: x, b :: y, [] => by show touch (a :: x) (b :: y) = (touch (a :: x) (b :: y) || false); rw [or_false']
  | a :: x, b :: y, c :: z => by
    show ((nzb a && nzb (b + c)) || touch x (zadd y z)) = (((nzb a && nzb b) || touch x y) || ((nzb a && nzb c) || touch x z))
    rw [nzb_add_eq, touch_zadd x y z]
    cases nzb a <;> cases nzb b <;> cases nzb c <;> cases touch x y <;> cases touch x z <;> rfl

theorem cnt_or {α : Type} (f g : α → Bool) : ∀ l : List α, cnt (l.map (fun r => f r || g r)) ≤ cnt (l.map f) + cnt (l.map g)
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := cnt_or f g l
    show cnt ((f a || g a) :: l.map _) ≤ cnt (f a :: l.map f) + cnt (g a :: l.map g)
    cases hf : f a <;> cases hg : g a
    · exact ih
    · show cnt _ + 1 ≤ cnt _ + (cnt _ + 1); exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ (cnt _ + 1) + cnt _
      rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ (cnt _ + 1) + (cnt _ + 1)
      rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_trans ih (Nat.add_le_add_left (Nat.le_succ _) _))

/-- **At most 16d plaquettes touch p ∪ q.** -/
theorem sc_le (d : Nat) (LL : List Lk) (hLL : nodupL LL) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p q : Pq) :
    cnt ((Pn.map (vec LL)).map (fun r => touch r (zadd (vec LL p) (vec LL q)))) ≤ 4 * (2 * d) + 4 * (2 * d) := by
  have e : ∀ r, touch r (zadd (vec LL p) (vec LL q)) = (touch r (vec LL p) || touch r (vec LL q)) := fun r => touch_zadd r _ _
  rw [cnt_map_eq _ _ e]
  exact Nat.le_trans (cnt_or _ _ _) (Nat.add_le_add (deg_Zd d LL hLL Pn hnd hv p) (deg_Zd d LL hLL Pn hnd hv q))

end TouchCount

#print axioms TouchCount.touch_zadd
#print axioms TouchCount.cnt_or
#print axioms TouchCount.sc_le
