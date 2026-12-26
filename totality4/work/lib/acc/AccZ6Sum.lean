/-
  lib/acc/AccZ6Sum.lean — T46 shared library, P vs NP cell 5' (round 1278, linear jzs ladder L1).
  Sums over Z_6^k as nested sums over digit vectors (sumV), and invariance under the shift u -> u - v for functions
  that only read the first k digits (sum_shift). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Sqrt
namespace LibAccZ6Sum

/-- Digit vectors: cons d u has digit d at 0 and u t at t + 1. -/
def cons (d : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => d
  | t + 1 => u t

def s6 (g : Nat → Int) : Int := g 0 + g 1 + g 2 + g 3 + g 4 + g 5

/-- Sum over Z_6^k (vectors with digits below 6 in positions below k). -/
def sumV : Nat → ((Nat → Nat) → Int) → Int
  | 0, f => f (fun _ => 0)
  | k + 1, f => s6 (fun d => sumV k (fun u => f (cons d u)))

def Agree (k : Nat) (u u' : Nat → Nat) : Prop := ∀ t, t < k → u t = u' t
def Resp (k : Nat) (f : (Nat → Nat) → Int) : Prop := ∀ u u', Agree k u u' → f u = f u'

/-- u - v coordinatewise mod 6. -/
def sub (u v : Nat → Nat) (t : Nat) : Nat := (u t + 5 * v t) % 6

def tl (v : Nat → Nat) (t : Nat) : Nat := v (t + 1)

theorem resp_cons (k : Nat) (f : (Nat → Nat) → Int) (hf : Resp (k + 1) f) (d : Nat) : Resp k (fun u => f (cons d u)) :=
  fun u u' h => hf _ _ (fun t ht => by
    cases t with
    | zero => rfl
    | succ t => exact h t (Nat.lt_of_succ_lt_succ ht))

theorem sub_cons (d : Nat) (u v : Nat → Nat) (k : Nat) :
    Agree (k + 1) (sub (cons d u) v) (cons ((d + 5 * v 0) % 6) (sub u (tl v))) := fun t _ => by
  cases t with
  | zero => rfl
  | succ t => rfl

theorem six_pos : 0 < 6 := Nat.zero_lt_succ 5

theorem mod6_red (d w : Nat) : (d + 5 * w) % 6 = (d + 5 * (w % 6)) % 6 := by
  rw [LibNatMod.mod_eq_md six_pos (d + 5 * w), LibNatMod.mod_eq_md six_pos w,
    LibNatMod.mod_eq_md six_pos (d + 5 * LibMod.md 6 w), ← LibMod.md_add_r six_pos d (5 * LibMod.md 6 w),
    LibMod.md_mul_r six_pos, LibMod.md_add_r six_pos]

theorem s6_congr (g h : Nat → Int) (e : ∀ d, g d = h d) : s6 g = s6 h := by
  unfold s6; rw [e 0, e 1, e 2, e 3, e 4, e 5]

theorem s6_shift (G : Nat → Int) (w : Nat) : s6 (fun d => G ((d + 5 * w) % 6)) = s6 G := by
  have e : s6 (fun d => G ((d + 5 * w) % 6)) = s6 (fun d => G ((d + 5 * (w % 6)) % 6)) := by
    exact s6_congr _ _ (fun d => by rw [mod6_red d w])
  rw [e]
  have hw : w % 6 < 6 := by rw [LibNatMod.mod_eq_md (Nat.zero_lt_succ 5)]; exact LibMod.md_lt (Nat.zero_lt_succ 5) w
  generalize w % 6 = z at hw
  unfold s6
  match z, hw with
  | 0, _ => rfl
  | 1, _ => show G 5 + G 0 + G 1 + G 2 + G 3 + G 4 = G 0 + G 1 + G 2 + G 3 + G 4 + G 5; lib_int
  | 2, _ => show G 4 + G 5 + G 0 + G 1 + G 2 + G 3 = G 0 + G 1 + G 2 + G 3 + G 4 + G 5; lib_int
  | 3, _ => show G 3 + G 4 + G 5 + G 0 + G 1 + G 2 = G 0 + G 1 + G 2 + G 3 + G 4 + G 5; lib_int
  | 4, _ => show G 2 + G 3 + G 4 + G 5 + G 0 + G 1 = G 0 + G 1 + G 2 + G 3 + G 4 + G 5; lib_int
  | 5, _ => show G 1 + G 2 + G 3 + G 4 + G 5 + G 0 = G 0 + G 1 + G 2 + G 3 + G 4 + G 5; lib_int
  | z + 6, hw => exact absurd (Nat.lt_of_add_lt_add_right (show z + 6 < 0 + 6 from hw)) (Nat.not_lt_zero z)

theorem sumV_congr : ∀ (k : Nat) (f g : (Nat → Nat) → Int), (∀ u, f u = g u) → sumV k f = sumV k g
  | 0, _, _, h => h _
  | k + 1, _, _, h => s6_congr _ _ (fun d => sumV_congr k _ _ (fun u => h (cons d u)))

/-- **sum_shift.** Sums over Z_6^k do not change under u ↦ u - v. -/
theorem sum_shift : ∀ (k : Nat) (f : (Nat → Nat) → Int) (v : Nat → Nat), Resp k f →
    sumV k (fun u => f (sub u v)) = sumV k f
  | 0, f, v, hf => hf _ _ (fun t ht => absurd ht (Nat.not_lt_zero t))
  | k + 1, f, v, hf => by
    show s6 (fun d => sumV k (fun u => f (sub (cons d u) v))) = s6 (fun d => sumV k (fun u => f (cons d u)))
    have e1 : ∀ d, sumV k (fun u => f (sub (cons d u) v)) = sumV k (fun u => f (cons ((d + 5 * v 0) % 6) u)) := fun d => by
      rw [← sum_shift k (fun u => f (cons ((d + 5 * v 0) % 6) u)) (tl v) (resp_cons k f hf _)]
      exact sumV_congr k _ _ (fun u => hf _ _ (sub_cons d u v k))
    rw [s6_congr _ _ e1]
    exact s6_shift (fun d => sumV k (fun u => f (cons d u))) (v 0)

end LibAccZ6Sum

#print axioms LibAccZ6Sum.resp_cons
#print axioms LibAccZ6Sum.sub_cons
#print axioms LibAccZ6Sum.six_pos
#print axioms LibAccZ6Sum.mod6_red
#print axioms LibAccZ6Sum.s6_congr
#print axioms LibAccZ6Sum.s6_shift
#print axioms LibAccZ6Sum.sumV_congr
#print axioms LibAccZ6Sum.sum_shift
