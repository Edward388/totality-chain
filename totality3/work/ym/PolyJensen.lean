/-
  ym/PolyJensen — T45, UV2 step (a): the tangent inequality of the even truncated exponential as a sum of squares.
  E n y = n! (1 + y + y²/2! + … + y^n/n!)  (integer form: E 0 = 1, E (n+1) = y^{n+1} + (n+1) E n).
  Let C be a class of functions X → R that is closed under sums and contains the squares of a class Ad of functions closed under
  sums, products and constants (certificates over the codes of ym/HaarE are such a class).  Then for y, c in Ad and every m
      E_{2m+2}(y) − E_{2m+2}(c) − (2m+2)(y − c) E_{2m+1}(c)   is in C.
  So a positive functional satisfies Jensen's inequality for the truncated exponential.  Only squares are used, no pointwise positivity:
  E n y is the corner entry of (y + J)^n with J the symmetric Jacobi matrix J_{kk} = 2k+1, J_{k,k+1} = k+1 of the weight e^{−t}
  (E n y = ∫ (y+t)^n e^{−t} dt), so that even powers are squares of vectors.
    T_comm, ip_T  the operators T y = y + J commute and are symmetric on finitely supported vectors
    corner        the corner entry of (y + J)^n is E n y
    pow_tan       |U^{m+1}d|² − |V^{m+1}d|² − (m+1)(|V^m U d|² − |V^{m+1}d|²) is in C
    tangent_E     **the statement above**
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.ThetaDup3

namespace PolyJensen

open YMChain LinkIntegral SU2Char

variable {A : Type} (KA : DetChain.CRing A)

/-! ## the Jacobi matrix -/

def J (d : Nat → A) : Nat → A
  | 0 => KA.add (d 0) (d 1)
  | k + 1 => KA.add (KA.mul (cN KA (2 * k + 3)) (d (k + 1))) (KA.add (KA.mul (cN KA (k + 2)) (d (k + 2))) (KA.mul (cN KA (k + 1)) (d k)))

def T (y : A) (d : Nat → A) (k : Nat) : A := KA.add (KA.mul y (d k)) (J KA d k)

def itr (y : A) : Nat → (Nat → A) → Nat → A
  | 0, d => d
  | m + 1, d => itr y m (T KA y d)

theorem J_congr (d e : Nat → A) (h : ∀ k, d k = e k) : ∀ k, J KA d k = J KA e k
  | 0 => by
    show KA.add (d 0) (d 1) = KA.add (e 0) (e 1)
    rw [h 0, h 1]
  | k + 1 => by
    show KA.add (KA.mul _ (d (k + 1))) (KA.add (KA.mul _ (d (k + 2))) (KA.mul _ (d k)))
      = KA.add (KA.mul _ (e (k + 1))) (KA.add (KA.mul _ (e (k + 2))) (KA.mul _ (e k)))
    rw [h (k + 1), h (k + 2), h k]

theorem T_congr (y : A) (d e : Nat → A) (h : ∀ k, d k = e k) (k : Nat) : T KA y d k = T KA y e k := by
  unfold T
  rw [h k, J_congr KA d e h k]

theorem itr_congr (y : A) : ∀ m (d e : Nat → A), (∀ k, d k = e k) → ∀ k, itr KA y m d k = itr KA y m e k
  | 0, _, _, h => h
  | m + 1, d, e, h => itr_congr y m _ _ (T_congr KA y d e h)

theorem J_lin (z : A) (d e : Nat → A) : ∀ k, J KA (fun j => KA.add (KA.mul z (d j)) (e j)) k = KA.add (KA.mul z (J KA d k)) (J KA e k)
  | 0 => by
    show KA.add (KA.add (KA.mul z (d 0)) (e 0)) (KA.add (KA.mul z (d 1)) (e 1)) = KA.add (KA.mul z (KA.add (d 0) (d 1))) (KA.add (e 0) (e 1))
    lib_ring
  | k + 1 => by
    show KA.add (KA.mul (cN KA (2 * k + 3)) (KA.add (KA.mul z (d (k + 1))) (e (k + 1))))
        (KA.add (KA.mul (cN KA (k + 2)) (KA.add (KA.mul z (d (k + 2))) (e (k + 2)))) (KA.mul (cN KA (k + 1)) (KA.add (KA.mul z (d k)) (e k))))
      = KA.add (KA.mul z (KA.add (KA.mul (cN KA (2 * k + 3)) (d (k + 1))) (KA.add (KA.mul (cN KA (k + 2)) (d (k + 2))) (KA.mul (cN KA (k + 1)) (d k)))))
        (KA.add (KA.mul (cN KA (2 * k + 3)) (e (k + 1))) (KA.add (KA.mul (cN KA (k + 2)) (e (k + 2))) (KA.mul (cN KA (k + 1)) (e k))))
    generalize cN KA (2 * k + 3) = p
    generalize cN KA (k + 2) = q
    generalize cN KA (k + 1) = r
    lib_ring

theorem T_comm (y z : A) (d : Nat → A) (k : Nat) : T KA y (T KA z d) k = T KA z (T KA y d) k := by
  have a : J KA (T KA z d) k = KA.add (KA.mul z (J KA d k)) (J KA (J KA d) k) := J_lin KA z d (J KA d) k
  have b : J KA (T KA y d) k = KA.add (KA.mul y (J KA d k)) (J KA (J KA d) k) := J_lin KA y d (J KA d) k
  show KA.add (KA.mul y (KA.add (KA.mul z (d k)) (J KA d k))) (J KA (T KA z d) k)
    = KA.add (KA.mul z (KA.add (KA.mul y (d k)) (J KA d k))) (J KA (T KA y d) k)
  rw [a, b]
  lib_ring

/-- the powers of one operator commute with the other -/
theorem itr_T (y z : A) : ∀ m (d : Nat → A) k, itr KA y m (T KA z d) k = T KA z (itr KA y m d) k
  | 0, _, _ => rfl
  | m + 1, d, k => by
    show itr KA y m (T KA y (T KA z d)) k = T KA z (itr KA y m (T KA y d)) k
    rw [itr_congr KA y m _ _ (T_comm KA y z d) k]
    exact itr_T y z m (T KA y d) k

/-! ## finite support and symmetry -/

def Sup (d : Nat → A) (n : Nat) : Prop := ∀ k, n ≤ k → d k = KA.zero

theorem sup_J (d : Nat → A) (n : Nat) (h : Sup KA d n) : Sup KA (J KA d) (n + 1)
  | 0, hk => absurd hk (Nat.not_succ_le_zero n)
  | k + 1, hk => by
    have h0 := Nat.le_of_succ_le_succ hk
    show KA.add (KA.mul _ (d (k + 1))) (KA.add (KA.mul _ (d (k + 2))) (KA.mul _ (d k))) = KA.zero
    rw [h k h0, h (k + 1) (Nat.le_succ_of_le h0), h (k + 2) (Nat.le_succ_of_le (Nat.le_succ_of_le h0))]
    lib_ring

theorem sup_T (y : A) (d : Nat → A) (n : Nat) (h : Sup KA d n) : Sup KA (T KA y d) (n + 1) := fun k hk => by
  show KA.add (KA.mul y (d k)) (J KA d k) = KA.zero
  rw [h k (Nat.le_of_succ_le hk), sup_J KA d n h k hk]
  lib_ring

theorem sup_itr (y : A) : ∀ m (d : Nat → A) n, Sup KA d n → Sup KA (itr KA y m d) (n + m)
  | 0, _, _, h => h
  | m + 1, d, n, h => by
    have a := sup_itr y m (T KA y d) (n + 1) (sup_T KA y d n h)
    rw [show n + 1 + m = n + (m + 1) by lib_nat] at a
    exact a

def ip (N : Nat) (d e : Nat → A) : A := QBinom.sumN KA (fun k => KA.mul (d k) (e k)) N

theorem ip_congr (d d' e e' : Nat → A) (h : ∀ k, d k = d' k) (h' : ∀ k, e k = e' k) : ∀ N, ip KA N d e = ip KA N d' e'
  | 0 => rfl
  | N + 1 => by
    show KA.add (ip KA N d e) (KA.mul (d N) (e N)) = KA.add (ip KA N d' e') (KA.mul (d' N) (e' N))
    rw [ip_congr d d' e e' h h' N, h N, h' N]

theorem ip_J (d e : Nat → A) : ∀ N, ip KA (N + 1) (J KA d) e = KA.add (ip KA (N + 1) d (J KA e))
    (KA.mul (cN KA (N + 1)) (KA.add (KA.mul (d (N + 1)) (e N)) (KA.neg (KA.mul (d N) (e (N + 1))))))
  | 0 => by
    show KA.add KA.zero (KA.mul (KA.add (d 0) (d 1)) (e 0)) = KA.add (KA.add KA.zero (KA.mul (d 0) (KA.add (e 0) (e 1))))
      (KA.mul (KA.add KA.one KA.zero) (KA.add (KA.mul (d 1) (e 0)) (KA.neg (KA.mul (d 0) (e 1)))))
    lib_ring
  | N + 1 => by
    have ih := ip_J d e N
    show KA.add (ip KA (N + 1) (J KA d) e)
        (KA.mul (KA.add (KA.mul (cN KA (2 * N + 3)) (d (N + 1))) (KA.add (KA.mul (cN KA (N + 2)) (d (N + 2))) (KA.mul (cN KA (N + 1)) (d N)))) (e (N + 1)))
      = KA.add (KA.add (ip KA (N + 1) d (J KA e))
          (KA.mul (d (N + 1)) (KA.add (KA.mul (cN KA (2 * N + 3)) (e (N + 1))) (KA.add (KA.mul (cN KA (N + 2)) (e (N + 2))) (KA.mul (cN KA (N + 1)) (e N))))))
        (KA.mul (cN KA (N + 2)) (KA.add (KA.mul (d (N + 2)) (e (N + 1))) (KA.neg (KA.mul (d (N + 1)) (e (N + 2))))))
    rw [ih]
    generalize ip KA (N + 1) d (J KA e) = s
    generalize cN KA (2 * N + 3) = p
    generalize cN KA (N + 2) = q
    generalize cN KA (N + 1) = r
    lib_ring

theorem ip_split (y : A) (d f e : Nat → A) : ∀ N, ip KA N (fun k => KA.add (KA.mul y (d k)) (f k)) e = KA.add (KA.mul y (ip KA N d e)) (ip KA N f e)
  | 0 => by
    show KA.zero = KA.add (KA.mul y KA.zero) KA.zero
    lib_ring
  | N + 1 => by
    show KA.add (ip KA N (fun k => KA.add (KA.mul y (d k)) (f k)) e) (KA.mul (KA.add (KA.mul y (d N)) (f N)) (e N))
      = KA.add (KA.mul y (KA.add (ip KA N d e) (KA.mul (d N) (e N)))) (KA.add (ip KA N f e) (KA.mul (f N) (e N)))
    rw [ip_split y d f e N]
    lib_ring

theorem ip_comm (d e : Nat → A) : ∀ N, ip KA N d e = ip KA N e d
  | 0 => rfl
  | N + 1 => by
    show KA.add (ip KA N d e) (KA.mul (d N) (e N)) = KA.add (ip KA N e d) (KA.mul (e N) (d N))
    rw [ip_comm d e N]
    lib_ring

/-- **T y is symmetric on vectors supported below N + 1** -/
theorem ip_T (y : A) (d e : Nat → A) (N : Nat) (hd : Sup KA d (N + 1)) (he : Sup KA e (N + 1)) :
    ip KA (N + 1) (T KA y d) e = ip KA (N + 1) d (T KA y e) := by
  have a : ip KA (N + 1) (T KA y d) e = KA.add (KA.mul y (ip KA (N + 1) d e)) (ip KA (N + 1) (J KA d) e) := ip_split KA y d (J KA d) e (N + 1)
  have b : ip KA (N + 1) (T KA y e) d = KA.add (KA.mul y (ip KA (N + 1) e d)) (ip KA (N + 1) (J KA e) d) := ip_split KA y e (J KA e) d (N + 1)
  rw [a, ip_comm KA d (T KA y e), b, ip_J KA d e N, hd (N + 1) (Nat.le_refl _), he (N + 1) (Nat.le_refl _), ip_comm KA e d, ip_comm KA (J KA e) d]
  generalize ip KA (N + 1) d (J KA e) = s
  generalize ip KA (N + 1) d e = t
  generalize cN KA (N + 1) = r
  lib_ring

/-! ## the entries of (y + J)^n e_0 -/

def e0 : Nat → A
  | 0 => KA.one
  | _ + 1 => KA.zero

/-- n! times the truncated exponential -/
def E (y : A) : Nat → A
  | 0 => KA.one
  | n + 1 => KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (E y n))

def G (y : A) : Nat → Nat → A
  | 0, k => e0 KA k
  | n + 1, 0 => KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G y n 0))
  | n + 1, k + 1 => KA.mul (cN KA (n + 1)) (KA.add (G y n (k + 1)) (G y n k))

theorem G_zero (y : A) : ∀ n, G KA y n 0 = E KA y n
  | 0 => rfl
  | n + 1 => by
    show KA.add _ (KA.mul _ (G KA y n 0)) = KA.add _ (KA.mul _ (E KA y n))
    rw [G_zero y n]

theorem T_G (y : A) : ∀ n k, T KA y (G KA y n) k = G KA y (n + 1) k
  | 0, 0 => by
    show KA.add (KA.mul y KA.one) (KA.add KA.one KA.zero) = KA.add (KA.mul KA.one y) (KA.mul (KA.add KA.one KA.zero) KA.one)
    lib_ring
  | 0, 1 => by
    show KA.add (KA.mul y KA.zero) (KA.add (KA.mul (cN KA 3) KA.zero) (KA.add (KA.mul (cN KA 2) KA.zero) (KA.mul (KA.add KA.one KA.zero) KA.one)))
      = KA.mul (KA.add KA.one KA.zero) (KA.add KA.zero KA.one)
    generalize cN KA 3 = p
    generalize cN KA 2 = q
    lib_ring
  | 0, k + 2 => by
    show KA.add (KA.mul y KA.zero) (KA.add (KA.mul (cN KA (2 * (k + 1) + 3)) KA.zero) (KA.add (KA.mul (cN KA (k + 1 + 2)) KA.zero)
      (KA.mul (cN KA (k + 1 + 1)) KA.zero))) = KA.mul (KA.add KA.one KA.zero) (KA.add KA.zero KA.zero)
    generalize cN KA (2 * (k + 1) + 3) = p
    generalize cN KA (k + 1 + 2) = q
    generalize cN KA (k + 1 + 1) = r
    lib_ring
  | n + 1, 0 => by
    have h := T_G y n 0
    change KA.add (KA.mul y (G KA y n 0)) (KA.add (G KA y n 0) (G KA y n 1)) = KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0)) at h
    show KA.add (KA.mul y (KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0))))
        (KA.add (KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0))) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n 1) (G KA y n 0))))
      = KA.add (KA.mul (pwR KA y (n + 1)) y) (KA.mul (KA.add KA.one (cN KA (n + 1))) (KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0))))
    generalize G KA y n 0 = g0 at h ⊢
    generalize G KA y n 1 = g1 at h ⊢
    generalize pwR KA y (n + 1) = p at h ⊢
    generalize cN KA (n + 1) = c at h ⊢
    have e : KA.add (KA.mul y (KA.add p (KA.mul c g0))) (KA.add (KA.add p (KA.mul c g0)) (KA.mul c (KA.add g1 g0)))
      = KA.add (KA.add (KA.mul y p) (KA.add p (KA.mul c g0))) (KA.mul c (KA.add (KA.mul y g0) (KA.add g0 g1))) := by lib_ring
    rw [e, h]
    lib_ring
  | n + 1, 1 => by
    have h := T_G y n 0
    have h' := T_G y n 1
    change KA.add (KA.mul y (G KA y n 0)) (KA.add (G KA y n 0) (G KA y n 1)) = KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0)) at h
    change KA.add (KA.mul y (G KA y n 1)) (KA.add (KA.mul (cN KA 3) (G KA y n 1)) (KA.add (KA.mul (cN KA 2) (G KA y n 2)) (KA.mul (cN KA 1) (G KA y n 0))))
      = KA.mul (cN KA (n + 1)) (KA.add (G KA y n 1) (G KA y n 0)) at h'
    show KA.add (KA.mul y (KA.mul (cN KA (n + 1)) (KA.add (G KA y n 1) (G KA y n 0))))
        (KA.add (KA.mul (cN KA 3) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n 1) (G KA y n 0))))
          (KA.add (KA.mul (cN KA 2) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n 2) (G KA y n 1))))
            (KA.mul (cN KA 1) (KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0))))))
      = KA.mul (KA.add KA.one (cN KA (n + 1))) (KA.add (KA.mul (cN KA (n + 1)) (KA.add (G KA y n 1) (G KA y n 0)))
          (KA.add (pwR KA y (n + 1)) (KA.mul (cN KA (n + 1)) (G KA y n 0))))
    generalize G KA y n 0 = g0 at h h' ⊢
    generalize G KA y n 1 = g1 at h h' ⊢
    generalize G KA y n 2 = g2 at h' ⊢
    generalize pwR KA y (n + 1) = p at h h' ⊢
    generalize cN KA (n + 1) = c at h h' ⊢
    have e : ∀ a b : A, KA.add (KA.mul y (KA.mul c (KA.add g1 g0))) (KA.add (KA.mul (cN KA 3) (KA.mul c (KA.add g1 g0)))
        (KA.add (KA.mul (cN KA 2) (KA.mul c (KA.add g2 g1))) (KA.mul (cN KA 1) (KA.add p (KA.mul c g0)))))
      = KA.add (KA.mul c (KA.add (KA.add (KA.mul y g0) (KA.add g0 g1))
          (KA.add (KA.mul y g1) (KA.add (KA.mul (cN KA 3) g1) (KA.add (KA.mul (cN KA 2) g2) (KA.mul (cN KA 1) g0))))))
        (KA.add (KA.mul c (KA.add g1 g0)) (KA.add p (KA.mul c g0))) := fun _ _ => by
      unfold cN
      lib_ring
    rw [e y y, h, h']
    lib_ring
  | n + 1, k + 2 => by
    have h := T_G y n (k + 1)
    have h' := T_G y n (k + 2)
    change KA.add (KA.mul y (G KA y n (k + 1))) (KA.add (KA.mul (cN KA (2 * k + 3)) (G KA y n (k + 1)))
        (KA.add (KA.mul (cN KA (k + 2)) (G KA y n (k + 2))) (KA.mul (cN KA (k + 1)) (G KA y n k))))
      = KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 1)) (G KA y n k)) at h
    change KA.add (KA.mul y (G KA y n (k + 2))) (KA.add (KA.mul (cN KA (2 * k + 5)) (G KA y n (k + 2)))
        (KA.add (KA.mul (cN KA (k + 3)) (G KA y n (k + 3))) (KA.mul (cN KA (k + 2)) (G KA y n (k + 1)))))
      = KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 2)) (G KA y n (k + 1))) at h'
    show KA.add (KA.mul y (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 2)) (G KA y n (k + 1)))))
        (KA.add (KA.mul (cN KA (2 * k + 5)) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 2)) (G KA y n (k + 1)))))
          (KA.add (KA.mul (cN KA (k + 3)) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 3)) (G KA y n (k + 2)))))
            (KA.mul (cN KA (k + 2)) (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 1)) (G KA y n k))))))
      = KA.mul (KA.add KA.one (cN KA (n + 1))) (KA.add (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 2)) (G KA y n (k + 1))))
          (KA.mul (cN KA (n + 1)) (KA.add (G KA y n (k + 1)) (G KA y n k))))
    have c5 : cN KA (2 * k + 5) = KA.add KA.one (KA.add KA.one (cN KA (2 * k + 3))) := rfl
    have c3 : cN KA (k + 3) = KA.add KA.one (KA.add KA.one (cN KA (k + 1))) := rfl
    have c2 : cN KA (k + 2) = KA.add KA.one (cN KA (k + 1)) := rfl
    rw [c5, c3, c2] at h' ⊢
    rw [c2] at h
    generalize G KA y n k = g0 at h h' ⊢
    generalize G KA y n (k + 1) = g1 at h h' ⊢
    generalize G KA y n (k + 2) = g2 at h h' ⊢
    generalize G KA y n (k + 3) = g3 at h' ⊢
    generalize cN KA (n + 1) = c at h h' ⊢
    generalize cN KA (2 * k + 3) = p at h h' ⊢
    generalize cN KA (k + 1) = q at h h' ⊢
    have e : KA.add (KA.mul y (KA.mul c (KA.add g2 g1))) (KA.add (KA.mul (KA.add KA.one (KA.add KA.one p)) (KA.mul c (KA.add g2 g1)))
        (KA.add (KA.mul (KA.add KA.one (KA.add KA.one q)) (KA.mul c (KA.add g3 g2))) (KA.mul (KA.add KA.one q) (KA.mul c (KA.add g1 g0)))))
      = KA.add (KA.mul c (KA.add
          (KA.add (KA.mul y g1) (KA.add (KA.mul p g1) (KA.add (KA.mul (KA.add KA.one q) g2) (KA.mul q g0))))
          (KA.add (KA.mul y g2) (KA.add (KA.mul (KA.add KA.one (KA.add KA.one p)) g2)
            (KA.add (KA.mul (KA.add KA.one (KA.add KA.one q)) g3) (KA.mul (KA.add KA.one q) g1))))))
        (KA.add (KA.mul c (KA.add g2 g1)) (KA.mul c (KA.add g1 g0))) := by lib_ring
    rw [e, h, h']
    lib_ring

theorem itr_G (y : A) : ∀ m n k, itr KA y m (G KA y n) k = G KA y (n + m) k
  | 0, _, _ => rfl
  | m + 1, n, k => by
    show itr KA y m (T KA y (G KA y n)) k = _
    rw [itr_congr KA y m _ _ (T_G KA y n) k, itr_G y m (n + 1) k, show n + 1 + m = n + (m + 1) by lib_nat]

/-- **the corner entry of (y + J)^n is E n y** -/
theorem corner (y : A) (n : Nat) : itr KA y n (e0 KA) 0 = E KA y n := by
  have h := itr_G KA y n 0 0
  rw [Nat.zero_add, G_zero] at h
  exact h

theorem sup_e0 : Sup KA (e0 KA) 1
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem ip_e0 (d : Nat → A) : ∀ N, ip KA (N + 1) (e0 KA) d = d 0
  | 0 => by
    show KA.add KA.zero (KA.mul KA.one (d 0)) = d 0
    lib_ring
  | N + 1 => by
    show KA.add (ip KA (N + 1) (e0 KA) d) (KA.mul KA.zero (d (N + 1))) = d 0
    rw [ip_e0 d N]
    lib_ring

/-- a power moves from one side of the product to the other -/
theorem ip_itr (y : A) (N : Nat) : ∀ m (d e : Nat → A) n, Sup KA d n → Sup KA e n → n + m ≤ N + 1 →
    ip KA (N + 1) (itr KA y m d) e = ip KA (N + 1) d (itr KA y m e)
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, d, e, n, hd, he, h => by
    have h2 : n + 1 + m ≤ N + 1 := by
      rw [show n + 1 + m = n + (m + 1) by lib_nat]
      exact h
    have hs : ∀ f : Nat → A, Sup KA f n → Sup KA f (n + 1) := fun f hf k hk => hf k (Nat.le_of_succ_le hk)
    have hN : ∀ f : Nat → A, Sup KA f (n + m) → Sup KA f (N + 1) := fun f hf k hk =>
      hf k (Nat.le_trans (Nat.le_trans (Nat.le_succ (n + m)) h) hk)
    show ip KA (N + 1) (itr KA y m (T KA y d)) e = ip KA (N + 1) d (itr KA y m (T KA y e))
    rw [ip_itr y N m (T KA y d) e (n + 1) (sup_T KA y d n hd) (hs e he) h2,
      ip_T KA y d (itr KA y m e) N (hN d (fun k hk => hd k (Nat.le_trans (Nat.le_add_right n m) hk))) (hN _ (sup_itr KA y m e n he))]
    exact ip_congr KA _ _ _ _ (fun _ => rfl) (fun k => (itr_T KA y y m e k).symm) (N + 1)

theorem itr_add (y : A) : ∀ m n (d : Nat → A) k, itr KA y m (itr KA y n d) k = itr KA y (m + n) d k
  | m, 0, _, _ => rfl
  | m, n + 1, d, k => itr_add y m n (T KA y d) k

theorem ip_corner (y : A) (N m n : Nat) (h : 1 + n + m ≤ N + 1) :
    ip KA (N + 1) (itr KA y m (e0 KA)) (itr KA y n (e0 KA)) = E KA y (m + n) := by
  rw [ip_itr KA y N m (e0 KA) (itr KA y n (e0 KA)) (1 + n) (fun k hk => sup_e0 KA k (Nat.le_trans (Nat.le_add_right 1 n) hk))
    (sup_itr KA y n (e0 KA) 1 (sup_e0 KA)) h, ip_e0, itr_add, corner]

/-! ## squares -/

section pos
variable {X R : Type} (K : DetChain.CRing R) (Ad C : (X → R) → Prop)
  (aext : ∀ f g, (∀ x, f x = g x) → Ad f → Ad g) (aadd : ∀ f g, Ad f → Ad g → Ad (fun x => K.add (f x) (g x)))
  (amul : ∀ f g, Ad f → Ad g → Ad (fun x => K.mul (f x) (g x))) (aconst : ∀ a, Ad (fun _ => a))
  (cext : ∀ f g, (∀ x, f x = g x) → C f → C g) (cadd : ∀ f g, C f → C g → C (fun x => K.add (f x) (g x)))
  (csq : ∀ f, Ad f → C (fun x => K.mul (f x) (f x)))

include aext aadd amul aconst in
theorem ad_T (y : X → R) (hy : Ad y) (d : X → Nat → R) (hd : ∀ k, Ad (fun x => d x k)) : ∀ k, Ad (fun x => T K (y x) (d x) k)
  | 0 => aadd _ _ (amul _ _ hy (hd 0)) (aadd _ _ (hd 0) (hd 1))
  | k + 1 => aadd _ _ (amul _ _ hy (hd (k + 1))) (aadd _ _ (amul _ _ (aconst (cN K (2 * k + 3))) (hd (k + 1)))
      (aadd _ _ (amul _ _ (aconst (cN K (k + 2))) (hd (k + 2))) (amul _ _ (aconst (cN K (k + 1))) (hd k))))

include aext aadd amul aconst in
theorem ad_itr (y : X → R) (hy : Ad y) : ∀ m (d : X → Nat → R), (∀ k, Ad (fun x => d x k)) → ∀ k, Ad (fun x => itr K (y x) m (d x) k)
  | 0, _, hd => hd
  | m + 1, d, hd => ad_itr y hy m (fun x => T K (y x) (d x)) (ad_T K Ad aext aadd amul aconst y hy d hd)

include aconst cext cadd csq in
theorem c_nat (f : X → R) (hf : C f) : ∀ n, C (fun x => K.mul (cN K n) (f x))
  | 0 => cext _ _ (fun x => by
      show K.mul K.zero K.zero = K.mul K.zero (f x)
      lib_ring) (csq _ (aconst K.zero))
  | n + 1 => cext _ _ (fun x => by
      show K.add (f x) (K.mul (cN K n) (f x)) = K.mul (K.add K.one (cN K n)) (f x)
      lib_ring) (cadd _ _ hf (c_nat f hf n))

include cext cadd csq in
theorem c_ip (d : X → Nat → R) (hd : ∀ k, Ad (fun x => d x k)) : ∀ N, C (fun x => ip K (N + 1) (d x) (d x))
  | 0 => cext _ _ (fun x => by
      show K.mul (d x 0) (d x 0) = K.add K.zero (K.mul (d x 0) (d x 0))
      lib_ring) (csq _ (hd 0))
  | N + 1 => cadd _ _ (c_ip d hd N) (csq _ (hd (N + 1)))

include aadd amul aconst cext cadd csq in
/-- |u − z|² -/
theorem c_dist (N : Nat) (u z : X → Nat → R) (hu : ∀ k, Ad (fun x => u x k)) (hz : ∀ k, Ad (fun x => z x k)) :
    C (fun x => K.add (K.add (ip K (N + 1) (u x) (u x)) (ip K (N + 1) (z x) (z x)))
      (K.neg (K.add (ip K (N + 1) (u x) (z x)) (ip K (N + 1) (u x) (z x))))) := by
  refine cext _ _ (fun x => ?_) (c_ip K Ad C cext cadd csq (fun x k => K.add (K.mul (K.neg K.one) (z x k)) (u x k))
    (fun k => aadd _ _ (amul _ _ (aconst (K.neg K.one)) (hz k)) (hu k)) N)
  show ip K (N + 1) (fun k => K.add (K.mul (K.neg K.one) (z x k)) (u x k)) (fun k => K.add (K.mul (K.neg K.one) (z x k)) (u x k)) = _
  rw [ip_split, ip_comm K (z x), ip_comm K (u x) (fun k => K.add (K.mul (K.neg K.one) (z x k)) (u x k)), ip_split, ip_split, ip_comm K (z x) (u x)]
  generalize ip K (N + 1) (u x) (z x) = a
  generalize ip K (N + 1) (u x) (u x) = b
  generalize ip K (N + 1) (z x) (z x) = c
  lib_ring

/-- the cross term: ⟨V^m U U d, V^{m+2} d⟩ = |V^{m+1} U d|² -/
theorem cross (y c : R) (N m n : Nat) (d : Nat → R) (hd : Sup K d n) (h : n + (m + 1) + 1 ≤ N + 1) :
    ip K (N + 1) (itr K c m (T K y (T K y d))) (itr K c (m + 2) d)
      = ip K (N + 1) (itr K c (m + 1) (T K y d)) (itr K c (m + 1) (T K y d)) := by
  have h2 : n + 1 + m + 1 ≤ N + 1 := by
    rw [show n + 1 + m + 1 = n + (m + 1) + 1 by lib_nat]
    exact h
  have sa : Sup K (itr K c m (T K y d)) (N + 1) := fun k hk =>
    sup_itr K c m _ _ (sup_T K y d n hd) k (Nat.le_trans (Nat.le_trans (Nat.le_succ _) h2) hk)
  have sz : Sup K (itr K c (m + 2) d) (N + 1) := fun k hk => sup_itr K c (m + 2) d n hd k (Nat.le_trans h hk)
  have sb : Sup K (itr K c (m + 1) (T K y d)) (N + 1) := fun k hk => sup_itr K c (m + 1) _ _ (sup_T K y d n hd) k (Nat.le_trans h2 hk)
  rw [ip_congr K _ _ _ _ (itr_T K c y m (T K y d)) (fun _ => rfl) (N + 1), ip_T K y _ _ N sa sz]
  have e1 : ∀ k, T K y (itr K c (m + 2) d) k = T K c (itr K c (m + 1) (T K y d)) k := fun k =>
    (itr_T K c y (m + 2) d k).symm.trans (itr_T K c c (m + 1) (T K y d) k)
  rw [ip_congr K _ _ _ _ (fun _ => rfl) e1 (N + 1), ← ip_T K c _ _ N sa sb]
  exact ip_congr K _ _ _ _ (fun k => (itr_T K c c m (T K y d) k).symm) (fun _ => rfl) (N + 1)

include aext aadd amul aconst cext cadd csq in
/-- **the tangent inequality for even powers** -/
theorem pow_tan (y c : X → R) (hy : Ad y) (hc : Ad c) (N : Nat) : ∀ m (d : X → Nat → R) n, (∀ k, Ad (fun x => d x k)) → (∀ x, Sup K (d x) n) →
    n + m + 1 ≤ N + 1 →
    C (fun x => K.add (ip K (N + 1) (itr K (y x) (m + 1) (d x)) (itr K (y x) (m + 1) (d x)))
      (K.neg (K.add (ip K (N + 1) (itr K (c x) (m + 1) (d x)) (itr K (c x) (m + 1) (d x))) (K.mul (cN K (m + 1))
        (K.add (ip K (N + 1) (itr K (c x) m (T K (y x) (d x))) (itr K (c x) m (T K (y x) (d x))))
          (K.neg (ip K (N + 1) (itr K (c x) (m + 1) (d x)) (itr K (c x) (m + 1) (d x)))))))))
  | 0, d, n, _, _, _ => cext _ _ (fun x => by
      show K.mul K.zero K.zero = K.add (ip K (N + 1) (T K (y x) (d x)) (T K (y x) (d x))) (K.neg (K.add (ip K (N + 1) (T K (c x) (d x)) (T K (c x) (d x)))
        (K.mul (K.add K.one K.zero) (K.add (ip K (N + 1) (T K (y x) (d x)) (T K (y x) (d x))) (K.neg (ip K (N + 1) (T K (c x) (d x)) (T K (c x) (d x))))))))
      generalize ip K (N + 1) (T K (y x) (d x)) (T K (y x) (d x)) = a
      generalize ip K (N + 1) (T K (c x) (d x)) (T K (c x) (d x)) = b
      lib_ring) (csq _ (aconst K.zero))
  | m + 1, d, n, ad, hd, h => by
    have h2 : n + 1 + m + 1 ≤ N + 1 := by
      rw [show n + 1 + m + 1 = n + (m + 1) + 1 by lib_nat]
      exact h
    have aU := ad_T K Ad aext aadd amul aconst y hy d ad
    have ih := pow_tan y c hy hc N m (fun x => T K (y x) (d x)) (n + 1) aU (fun x => sup_T K (y x) (d x) n (hd x)) h2
    have sq := c_dist K Ad C aadd amul aconst cext cadd csq N (fun x => itr K (c x) m (T K (y x) (T K (y x) (d x)))) (fun x => itr K (c x) (m + 2) (d x))
      (ad_itr K Ad aext aadd amul aconst c hc m _ (ad_T K Ad aext aadd amul aconst y hy _ aU)) (ad_itr K Ad aext aadd amul aconst c hc (m + 2) d ad)
    refine cext _ _ (fun x => ?_) (cadd _ _ ih (c_nat K Ad C aconst cext cadd csq _ sq (m + 1)))
    show K.add (K.add (ip K (N + 1) (itr K (y x) (m + 1) (T K (y x) (d x))) (itr K (y x) (m + 1) (T K (y x) (d x))))
        (K.neg (K.add (ip K (N + 1) (itr K (c x) (m + 1) (T K (y x) (d x))) (itr K (c x) (m + 1) (T K (y x) (d x)))) (K.mul (cN K (m + 1))
          (K.add (ip K (N + 1) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) (itr K (c x) m (T K (y x) (T K (y x) (d x)))))
            (K.neg (ip K (N + 1) (itr K (c x) (m + 1) (T K (y x) (d x))) (itr K (c x) (m + 1) (T K (y x) (d x))))))))))
        (K.mul (cN K (m + 1)) (K.add (K.add (ip K (N + 1) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) (itr K (c x) m (T K (y x) (T K (y x) (d x)))))
          (ip K (N + 1) (itr K (c x) (m + 2) (d x)) (itr K (c x) (m + 2) (d x))))
          (K.neg (K.add (ip K (N + 1) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) (itr K (c x) (m + 2) (d x)))
            (ip K (N + 1) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) (itr K (c x) (m + 2) (d x)))))))
      = K.add (ip K (N + 1) (itr K (y x) (m + 1) (T K (y x) (d x))) (itr K (y x) (m + 1) (T K (y x) (d x))))
        (K.neg (K.add (ip K (N + 1) (itr K (c x) (m + 2) (d x)) (itr K (c x) (m + 2) (d x))) (K.mul (K.add K.one (cN K (m + 1)))
          (K.add (ip K (N + 1) (itr K (c x) (m + 1) (T K (y x) (d x))) (itr K (c x) (m + 1) (T K (y x) (d x))))
            (K.neg (ip K (N + 1) (itr K (c x) (m + 2) (d x)) (itr K (c x) (m + 2) (d x))))))))
    rw [cross K (y x) (c x) N m n (d x) (hd x) h]
    generalize ip K (N + 1) (itr K (y x) (m + 1) (T K (y x) (d x))) (itr K (y x) (m + 1) (T K (y x) (d x))) = p1
    generalize ip K (N + 1) (itr K (c x) (m + 1) (T K (y x) (d x))) (itr K (c x) (m + 1) (T K (y x) (d x))) = p2
    generalize ip K (N + 1) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) (itr K (c x) m (T K (y x) (T K (y x) (d x)))) = p3
    generalize ip K (N + 1) (itr K (c x) (m + 2) (d x)) (itr K (c x) (m + 2) (d x)) = p4
    generalize cN K (m + 1) = t
    lib_ring

/-- the vector V^m U e_0 is V^{m+1} e_0 + (y − c) V^m e_0 -/
theorem shift (y c : R) (m k : Nat) : itr K c m (T K y (e0 K)) k
    = K.add (K.mul (K.add y (K.neg c)) (itr K c m (e0 K) k)) (itr K c (m + 1) (e0 K) k) := by
  rw [itr_T K c y m (e0 K) k, show itr K c (m + 1) (e0 K) k = itr K c m (T K c (e0 K)) k from rfl, itr_T K c c m (e0 K) k]
  unfold T
  lib_ring

include aext aadd amul aconst cext cadd csq in
/-- **Jensen's inequality for the truncated exponential, as a certificate** -/
theorem tangent_E (y c : X → R) (hy : Ad y) (hc : Ad c) (m : Nat) :
    C (fun x => K.add (E K (y x) (2 * m + 2)) (K.neg (K.add (E K (c x) (2 * m + 2))
      (K.mul (cN K (2 * m + 2)) (K.mul (K.add (y x) (K.neg (c x))) (E K (c x) (2 * m + 1))))))) := by
  have ae : ∀ k, Ad (fun _ : X => e0 K k) := fun k => aconst _
  have p := pow_tan K Ad C aext aadd amul aconst cext cadd csq y c hy hc (2 * m + 2) m (fun _ => e0 K) 1 ae (fun _ => sup_e0 K)
    (Nat.succ_le_succ (by
      rw [show 2 * m + 2 = 1 + m + (m + 1) by lib_nat]
      exact Nat.le_add_right _ _))
  have hyc : Ad (fun x => K.add (y x) (K.neg (c x))) :=
    aext _ _ (fun x => by
      show K.add (y x) (K.mul (K.neg K.one) (c x)) = _
      lib_ring) (aadd _ _ hy (amul _ _ (aconst (K.neg K.one)) hc))
  have s := c_nat K Ad C aconst cext cadd csq _ (c_ip K Ad C cext cadd csq (fun x k => K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k))
    (fun k => amul _ _ hyc (ad_itr K Ad aext aadd amul aconst c hc m _ ae k)) (2 * m + 2)) (m + 1)
  refine cext _ _ (fun x => ?_) (cadd _ _ p s)
  have l1 : 1 + (m + 1) + (m + 1) ≤ 2 * m + 2 + 1 := Nat.le_of_eq (by lib_nat)
  have l2 : 1 + m + (m + 1) ≤ 2 * m + 2 + 1 := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_succ (2 * m + 2))
  have q1 := ip_corner K (y x) (2 * m + 2) (m + 1) (m + 1) l1
  have q2 := ip_corner K (c x) (2 * m + 2) (m + 1) (m + 1) l1
  have q3 := ip_corner K (c x) (2 * m + 2) (m + 1) m l2
  rw [show m + 1 + (m + 1) = 2 * m + 2 by lib_nat] at q1 q2
  rw [show m + 1 + m = 2 * m + 1 by lib_nat] at q3
  -- |a v|² = a² |v|²
  have q4 : ip K (2 * m + 2 + 1) (fun k => K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k))
      (fun k => K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k))
      = K.mul (K.mul (K.add (y x) (K.neg (c x))) (K.add (y x) (K.neg (c x)))) (ip K (2 * m + 2 + 1) (itr K (c x) m (e0 K)) (itr K (c x) m (e0 K))) := by
    unfold ip
    rw [← QBinom.sumN_mul K]
    refine ThetaDup3.sumN_ext_lt K _ _ _ (fun k _ => ?_)
    show K.mul (K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k)) (K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k))
      = K.mul (K.mul (K.add (y x) (K.neg (c x))) (K.add (y x) (K.neg (c x)))) (K.mul (itr K (c x) m (e0 K) k) (itr K (c x) m (e0 K) k))
    generalize itr K (c x) m (e0 K) k = v
    lib_ring
  have q5 : ip K (2 * m + 2 + 1) (itr K (c x) m (T K (y x) (e0 K))) (itr K (c x) m (T K (y x) (e0 K)))
      = K.add (K.mul (K.mul (K.add (y x) (K.neg (c x))) (K.add (y x) (K.neg (c x)))) (ip K (2 * m + 2 + 1) (itr K (c x) m (e0 K)) (itr K (c x) m (e0 K))))
        (K.add (K.mul (K.add (K.add (y x) (K.neg (c x))) (K.add (y x) (K.neg (c x)))) (E K (c x) (2 * m + 1))) (E K (c x) (2 * m + 2))) := by
    rw [ip_congr K _ _ _ _ (shift K (y x) (c x) m) (shift K (y x) (c x) m), ip_split, ip_comm K (itr K (c x) m (e0 K)),
      ip_comm K (itr K (c x) (m + 1) (e0 K)) (fun k => _), ip_split, ip_split, ip_comm K (itr K (c x) m (e0 K)) (itr K (c x) (m + 1) (e0 K)), q2, q3]
    generalize ip K (2 * m + 2 + 1) (itr K (c x) m (e0 K)) (itr K (c x) m (e0 K)) = v
    generalize E K (c x) (2 * m + 1) = u
    generalize E K (c x) (2 * m + 2) = w
    lib_ring
  show K.add (K.add (ip K (2 * m + 2 + 1) (itr K (y x) (m + 1) (e0 K)) (itr K (y x) (m + 1) (e0 K)))
      (K.neg (K.add (ip K (2 * m + 2 + 1) (itr K (c x) (m + 1) (e0 K)) (itr K (c x) (m + 1) (e0 K))) (K.mul (cN K (m + 1))
        (K.add (ip K (2 * m + 2 + 1) (itr K (c x) m (T K (y x) (e0 K))) (itr K (c x) m (T K (y x) (e0 K))))
          (K.neg (ip K (2 * m + 2 + 1) (itr K (c x) (m + 1) (e0 K)) (itr K (c x) (m + 1) (e0 K)))))))))
      (K.mul (cN K (m + 1)) (ip K (2 * m + 2 + 1) (fun k => K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k))
        (fun k => K.mul (K.add (y x) (K.neg (c x))) (itr K (c x) m (e0 K) k)))) = _
  rw [q1, q2, q4, q5, show 2 * m + 2 = m + 1 + (m + 1) by lib_nat, SU2Char.cN_add K (m + 1) (m + 1)]
  generalize ip K (m + 1 + (m + 1) + 1) (itr K (c x) m (e0 K)) (itr K (c x) m (e0 K)) = v
  generalize E K (c x) (2 * m + 1) = u
  generalize E K (c x) (m + 1 + (m + 1)) = w
  generalize E K (y x) (m + 1 + (m + 1)) = z
  generalize cN K (m + 1) = t
  lib_ring

end pos

end PolyJensen

#print axioms PolyJensen.J_lin
#print axioms PolyJensen.T_comm
#print axioms PolyJensen.itr_T
#print axioms PolyJensen.sup_itr
#print axioms PolyJensen.ip_J
#print axioms PolyJensen.ip_T
#print axioms PolyJensen.T_G
#print axioms PolyJensen.corner
#print axioms PolyJensen.ip_itr
#print axioms PolyJensen.ip_corner
#print axioms PolyJensen.c_dist
#print axioms PolyJensen.cross
#print axioms PolyJensen.pow_tan
#print axioms PolyJensen.shift
#print axioms PolyJensen.tangent_E
