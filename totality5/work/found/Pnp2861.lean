/-
  T330 piece 2861. found/Pnp2861 -- H67 path (i), piece K6f-24e-3: the decider's size factors are polynomial.
  PB f means f n <= (n+2)^c for some c and all n. PB is closed under constants, the variable, (n+1)^k, sums,
  products and polynomial expressions pe e applied to a PB function (pb_pe, via pe_poly of Pnp2857 and
  (n+2)^c + 2 <= (n+2)^(c+2)). With s0 = (n+1)^(k+1), every size term of the decider is PB: Lv, t0v, Mv, hhv,
  kkv, QBv, SCv, the factor Gf of Pnp2859 (pb_Gf) and the no-side size Sp (pb_Sp). The proofs of the last lemmas are
  term-by-term applications of the closure rules, generated from the definitions.
    * PB, pb_c, pb_x, pb_s, pb_add, pb_mul, pow_mul', two_le, pw_two, pb_pe, pb_Lv, pb_t0v, pb_Mv, pb_hhv, pb_kkv,
      pb_QBv, pb_SCv, pb_Gf, pb_Sp.
  CIC dependence: none.
-/
import found.Pnp2859
import found.Pnp2857
import lib.Semi
namespace Found.Pnp2861
set_option autoImplicit false
open Found.Pnp2857 (pw_add2 one_le_pw k_le_pw pe_poly)

/-- f is bounded by a power of n + 2. -/
def PB (f : Nat -> Nat) : Prop := Exists fun c : Nat => forall n, f n ≤ (n + 2) ^ c

theorem pb_c (k : Nat) : PB (fun _ => k) := ⟨k, fun n => k_le_pw n k⟩

theorem pb_x : PB (fun n => n) := ⟨1, fun n => by
  show n ≤ (n + 2) ^ 0 * (n + 2)
  rw [Nat.pow_zero, Nat.one_mul]
  exact Nat.le_add_right n 2⟩

theorem pb_s (k : Nat) : PB (fun n => (n + 1) ^ k) := ⟨k, fun n => Nat.pow_le_pow_left (Nat.le_succ (n + 1)) k⟩

theorem pb_add (f g : Nat -> Nat) (hf : PB f) (hg : PB g) : PB (fun n => f n + g n) := by
  obtain ⟨ca, ha⟩ := hf
  obtain ⟨cb, hb⟩ := hg
  refine ⟨ca + cb + 1, fun n => ?_⟩
  show f n + g n ≤ (n + 2) ^ (ca + cb) * (n + 2)
  have h1 : f n ≤ (n + 2) ^ (ca + cb) :=
    Nat.le_trans (ha n) (Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.le_add_right ca cb))
  have h2 : g n ≤ (n + 2) ^ (ca + cb) :=
    Nat.le_trans (hb n) (Nat.pow_le_pow_right (Nat.succ_pos (n + 1)) (Nat.le_add_left cb ca))
  have h3 : (n + 2) ^ (ca + cb) + (n + 2) ^ (ca + cb) ≤ (n + 2) ^ (ca + cb) * (n + 2) := by
    rw [<- Nat.mul_two]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)
  exact Nat.le_trans (Nat.add_le_add h1 h2) h3

theorem pb_mul (f g : Nat -> Nat) (hf : PB f) (hg : PB g) : PB (fun n => f n * g n) := by
  obtain ⟨ca, ha⟩ := hf
  obtain ⟨cb, hb⟩ := hg
  refine ⟨ca + cb, fun n => ?_⟩
  show f n * g n ≤ (n + 2) ^ (ca + cb)
  rw [pw_add2]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem pow_mul' (x a : Nat) : forall d, (x ^ a) ^ d = x ^ (a * d)
  | 0 => rfl
  | d + 1 => by
    show (x ^ a) ^ d * x ^ a = x ^ (a * d + a)
    rw [pow_mul' x a d, pw_add2]

theorem two_le (n : Nat) : 2 ≤ n + 2 := Nat.le_add_left 2 n

theorem pw_two (n c : Nat) : (n + 2) ^ c + 2 ≤ (n + 2) ^ (c + 2) := by
  show (n + 2) ^ c + 2 ≤ (n + 2) ^ c * (n + 2) * (n + 2)
  have hP := one_le_pw n c
  have h4 : (n + 2) ^ c * 2 * 2 ≤ (n + 2) ^ c * (n + 2) * (n + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (two_le n)) (two_le n)
  have e : (n + 2) ^ c * 2 * 2 = (n + 2) ^ c + ((n + 2) ^ c + (n + 2) ^ c + (n + 2) ^ c) := by
    generalize (n + 2) ^ c = P
    lib_nat
  have h3 : 2 ≤ (n + 2) ^ c + (n + 2) ^ c + (n + 2) ^ c :=
    Nat.le_trans (Nat.add_le_add hP hP) (Nat.le_add_right _ _)
  rw [e] at h4
  exact Nat.le_trans (Nat.add_le_add_left h3 _) h4

theorem pb_pe (e : Found.Pnp3.PE) (f : Nat -> Nat) (hf : PB f) : PB (fun n => Found.Pnp3.pe e (f n)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := pe_poly e
  refine ⟨(c + 2) * d, fun n => ?_⟩
  have h1 : Found.Pnp3.pe e (f n) ≤ Found.Pnp3.pe e ((n + 2) ^ c) := Found.Pnp3.pe_mono _ _ (hc n) e
  have h2 := hd ((n + 2) ^ c)
  have h3 : ((n + 2) ^ c + 2) ^ d ≤ ((n + 2) ^ (c + 2)) ^ d := Nat.pow_le_pow_left (pw_two n c) d
  rw [pow_mul'] at h3
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem pb_Lv (k : Nat) : PB (fun n => Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => (((2 * ((n + 1) ^ (k + 1))) + 1) * ((n + 1) + ((n + 1) ^ (k + 1)))))
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 2
  exact pb_s (k + 1)
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_s (k + 1)

theorem pb_t0v (k : Nat) : PB (fun n => Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => ((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) * 42))
  refine pb_mul _ _ ?_ ?_
  exact pb_Lv k
  exact pb_c 42

theorem pb_Mv (k : Nat) : PB (fun n => Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => (((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) * 42) + 4))
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_Lv k
  exact pb_c 42
  exact pb_c 4

theorem pb_hhv (k : Nat) : PB (fun n => Found.Pnp2853.hhv n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => (((n + 3) * (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 1))
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 3
  exact pb_t0v k
  exact pb_c 1

theorem pb_kkv (k : Nat) : PB (fun n => Found.Pnp2853.kkv n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => ((((n + 3) * (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 1) + ((n + 3) * (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))))))
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 3
  exact pb_t0v k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 3
  exact pb_t0v k

theorem pb_QBv (k : Nat) : PB (fun n => Found.Pnp2853.QBv n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => ((((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + (42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))))) + 2) + (((42 + 42) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12)))))) + 2) + (((((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1) + ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1)) + 2) + ((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Mv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) * ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1)) + ((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) * ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1))) + 2) + ((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Mv n ((n + 1) ^ (k + 1)))) + 2) + 0))))))))
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_c 42
  exact pb_c 42
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_Mv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_Mv k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  exact pb_Mv k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_Mv k
  exact pb_c 2
  exact pb_c 0

theorem pb_SCv (k : Nat) (e : Found.Pnp3.PE) : PB (fun n => Found.Pnp2853.SCv e n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => ((Found.Pnp3.pe e ((((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + (42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))))) + 2) + (((42 + 42) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((2 * (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * (n + 1)) + 8))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((2 * (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * (n + 1)) + 8)))))) + 2) + (((((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1) + ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1)) + 2) + ((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Mv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) * ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1)) + ((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) * ((42 * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 1))) + 2) + ((((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Mv n ((n + 1) ^ (k + 1)))) + 2) + 0)))))))) + 1))
  refine pb_add _ _ ?_ ?_
  refine pb_pe e _ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_c 42
  exact pb_c 42
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 2
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 8
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 2
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 8
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_Mv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_Mv k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  exact pb_Mv k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 42
  exact pb_Lv k
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_Mv k
  exact pb_c 2
  exact pb_c 0
  exact pb_c 1

/-- **The size factor Gf is bounded by a power of n + 2.** -/
theorem pb_Gf (k : Nat) (e eP eB : Found.Pnp3.PE) : PB (fun n => Found.Pnp2859.Gf n ((n + 1) ^ (k + 1)) e eP eB) := by
  show PB (fun n => ((((((((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * (((((n + 2) + (((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) * (((Found.Pnp2853.kkv n ((n + 1) ^ (k + 1))) * (((Found.Pnp2853.QBv n ((n + 1) ^ (k + 1))) + 1) + (Found.Pnp2853.SCv e n ((n + 1) ^ (k + 1))))) + (((Found.Pnp2853.kkv n ((n + 1) ^ (k + 1))) + 1) * (3 * ((Found.Pnp2853.hhv n ((n + 1) ^ (k + 1))) + 1))))) + (((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + 1) * (3 * ((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + 1))))) + (((3 * (Found.Pnp2853.Mv n ((n + 1) ^ (k + 1)))) + 1) + ((4 * ((Found.Pnp2853.Mv n ((n + 1) ^ (k + 1))) + 1)) + (4 * (n + 1))))) + (n + 1)) + 3)) + ((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) * (((((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12)))))) + 2) + 2)) + 1) + (Found.Pnp3.pe eP ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + ((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.t0v n ((n + 1) ^ (k + 1)))) + 2) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) * ((4 * n) + 12)))))) + 2) + 2)))) + 1))) + ((((((n + 1) + (n + 1)) + ((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + 2)) + 1) + (Found.Pnp3.pe eB (((n + 1) + (n + 1)) + ((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + 2)))) + 4)) + (n + 1)) + (n + 1)) + 3) + 1) + (((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1)) + 2) + (((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) * ((4 * n) + 12))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1)) + 2) + (((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) * ((4 * n) + 12)))))) + 2) + 2)) + 1)) + (Found.Pnp3.pe eP ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1)) + 2) + (((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) * ((4 * n) + 12))))) + ((((n + 1) + (n + 1)) + 2) + ((((Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))) + 2) + (((((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) + ((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1)) + 2) + (((Found.Pnp2853.t0v n ((n + 1) ^ (k + 1))) + 1) * ((4 * n) + 12)))))) + 2) + 2)))))
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_Mv k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_kkv k
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_QBv k
  exact pb_c 1
  exact pb_SCv k e
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_kkv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  exact pb_c 3
  refine pb_add _ _ ?_ ?_
  exact pb_hhv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  exact pb_c 3
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 3
  exact pb_Mv k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  refine pb_add _ _ ?_ ?_
  exact pb_Mv k
  exact pb_c 1
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 3
  refine pb_mul _ _ ?_ ?_
  exact pb_Lv k
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  exact pb_c 2
  exact pb_c 2
  exact pb_c 1
  refine pb_pe eP _ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_t0v k
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  exact pb_t0v k
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  exact pb_c 2
  exact pb_c 2
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_c 2
  exact pb_c 1
  refine pb_pe eB _ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_c 2
  exact pb_c 4
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 3
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  exact pb_c 2
  exact pb_c 2
  exact pb_c 1
  refine pb_pe eP _ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_Lv k
  exact pb_Lv k
  exact pb_c 2
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  exact pb_c 2
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_t0v k
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 4
  exact pb_x
  exact pb_c 12
  exact pb_c 2
  exact pb_c 2

/-- **The no-side size is bounded by a power of n + 2.** -/
theorem pb_Sp (k : Nat) : PB (fun n => Found.Pnp2853.Sp n ((n + 1) ^ (k + 1))) := by
  show PB (fun n => (((3 + (((n + 1) + n) * (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1))))) + ((3 * (n + 1)) * ((n + 1) + n))) + (Found.Pnp2853.Lv n ((n + 1) ^ (k + 1)))))
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_c 3
  refine pb_mul _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_x
  exact pb_Lv k
  refine pb_mul _ _ ?_ ?_
  refine pb_mul _ _ ?_ ?_
  exact pb_c 3
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  refine pb_add _ _ ?_ ?_
  refine pb_add _ _ ?_ ?_
  exact pb_x
  exact pb_c 1
  exact pb_x
  exact pb_Lv k

end Found.Pnp2861

#print axioms Found.Pnp2861.pb_c
#print axioms Found.Pnp2861.pb_x
#print axioms Found.Pnp2861.pb_s
#print axioms Found.Pnp2861.pb_add
#print axioms Found.Pnp2861.pb_mul
#print axioms Found.Pnp2861.pow_mul'
#print axioms Found.Pnp2861.two_le
#print axioms Found.Pnp2861.pw_two
#print axioms Found.Pnp2861.pb_pe
#print axioms Found.Pnp2861.pb_Lv
#print axioms Found.Pnp2861.pb_t0v
#print axioms Found.Pnp2861.pb_Mv
#print axioms Found.Pnp2861.pb_hhv
#print axioms Found.Pnp2861.pb_kkv
#print axioms Found.Pnp2861.pb_QBv
#print axioms Found.Pnp2861.pb_SCv
#print axioms Found.Pnp2861.pb_Gf
#print axioms Found.Pnp2861.pb_Sp
