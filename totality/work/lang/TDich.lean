/-
  lang/TDich — the ℓ-adic dichotomy for a product in a Dedekind layer (LGL P2d-0, T4, K7c, MG9d-3b-3, toward the
  roots of the layer polynomial in Tower.galois). In a commutative ring with t^(e′+1) + l F = 0, F X = 1 + l^N Y
  and a test inM for (l, t) (the hypotheses of lang/TExp.t_exp), assume
    (units)      inM u = false ⇒ u u′ = 1 + l^(N+1) y for some u′, y          (lang/LayerU, lang/UnitNil)
    (valuation)  t^c = l^M a with c < (e′+1) M is impossible                  (lang/TVal.val_bound)
  If x β = l^M z, K + L = M and M + s = N + 1, then
      x = t^((e′+1) K) w + l^(N+1) y    or    β = t^((e′+1) L) w + l^(N+1) y                      (dich_or)
  (expand x and β t-adically; if both were a unit times a small power of t, then t^(i+j) = l^M a with
  i + j < (e′+1) M). With t^(e′+1) = l F′ the small factor is a multiple of l^K, resp. l^L (pow_t_l).
    lt_sum, prod_pow, dich_or, pw_pw', pow_t_l
  Lean 4 core plus lang/TExp and lang/TVal; proofs by hand (lib_ring), no axioms.
-/
import lang.TExp
import lang.TVal
import lib.RingTac

namespace TDich

open DetChain LibRing

theorem lt_sum (e j r i r2 K L : Nat) (hj : j + r + 1 = e * K) (hi : i + r2 + 1 = e * L) :
    j + i < e * (K + L) := by
  rw [Nat.mul_add, ← hj, ← hi]
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j r))
    (Nat.le_trans (Nat.le_add_right i r2) (Nat.le_succ _))

section
variable {R : Type} (K : CRing R)

/-- **a product of unit multiples of small powers of t in l^M R gives t^(i+j) in l^M R.** -/
theorem prod_pow (t l x β z u u' u2 u2' w w2 y1 y2 : R) (j i M s : Nat)
    (hx : x = K.add (K.mul (pw K t j) u) (K.mul (pw K l (M + s)) w))
    (hβ : β = K.add (K.mul (pw K t i) u2) (K.mul (pw K l (M + s)) w2))
    (hu : K.mul u u' = K.add K.one (K.mul (pw K l (M + s)) y1))
    (hu2 : K.mul u2 u2' = K.add K.one (K.mul (pw K l (M + s)) y2))
    (hxb : K.mul x β = K.mul (pw K l M) z) :
    pw K t (j + i) = K.mul (pw K l M)
      (K.add (K.mul z (K.mul u' u2'))
        (K.neg (K.mul (pw K l s)
          (K.add (K.mul (K.add (K.add (K.mul (K.mul (pw K t j) u) w2) (K.mul w (K.mul (pw K t i) u2)))
              (K.mul (pw K l (M + s)) (K.mul w w2))) (K.mul u' u2'))
            (K.mul (K.mul (pw K t j) (pw K t i))
              (K.add (K.add y1 y2) (K.mul (pw K l (M + s)) (K.mul y1 y2)))))))) := by
  rw [TVal.pw_add K t j i]
  have hLP : pw K l (M + s) = K.mul (pw K l M) (pw K l s) := TVal.pw_add K l M s
  calc K.mul (pw K t j) (pw K t i)
      = K.add (K.mul (K.mul (pw K t j) (pw K t i))
            (K.mul (K.add K.one (K.mul (pw K l (M + s)) y1)) (K.add K.one (K.mul (pw K l (M + s)) y2))))
          (K.neg (K.mul (pw K l (M + s)) (K.mul (K.mul (pw K t j) (pw K t i))
            (K.add (K.add y1 y2) (K.mul (pw K l (M + s)) (K.mul y1 y2)))))) := by lib_ring
    _ = K.add (K.mul (K.mul (pw K t j) (pw K t i)) (K.mul (K.mul u u') (K.mul u2 u2')))
          (K.neg (K.mul (pw K l (M + s)) (K.mul (K.mul (pw K t j) (pw K t i))
            (K.add (K.add y1 y2) (K.mul (pw K l (M + s)) (K.mul y1 y2)))))) := by rw [hu, hu2]
    _ = K.add (K.add (K.mul (K.mul x β) (K.mul u' u2'))
            (K.neg (K.mul (pw K l (M + s))
              (K.mul (K.add (K.add (K.mul (K.mul (pw K t j) u) w2) (K.mul w (K.mul (pw K t i) u2)))
                (K.mul (pw K l (M + s)) (K.mul w w2))) (K.mul u' u2')))))
          (K.neg (K.mul (pw K l (M + s)) (K.mul (K.mul (pw K t j) (pw K t i))
            (K.add (K.add y1 y2) (K.mul (pw K l (M + s)) (K.mul y1 y2)))))) := by
        rw [hx, hβ]
        lib_ring
    _ = _ := by
        rw [hxb, hLP]
        lib_ring

/-- **the dichotomy**: x β = l^M z, K + L = M ≤ N + 1 ⇒ x or β is t-adically small. -/
theorem dich_or (t F l X Y : R) (e' N : Nat) (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hX : K.mul F X = K.add K.one (K.mul (pw K l N) Y)) (inM : R → Bool)
    (hin : ∀ z, inM z = true → Exists fun a : R => Exists fun b : R => z = K.add (K.mul l a) (K.mul t b))
    (hout : ∀ u, inM u = false → Exists fun u' : R => Exists fun y : R =>
      K.mul u u' = K.add K.one (K.mul (pw K l (N + 1)) y))
    (M s : Nat) (hs : M + s = N + 1)
    (hval : ∀ (c : Nat) (a : R), c < (e' + 1) * M → pw K t c = K.mul (pw K l M) a → False)
    (K1 L1 : Nat) (hKL : K1 + L1 = M) (x β z : R) (hxb : K.mul x β = K.mul (pw K l M) z) :
    Or (Exists fun w : R => Exists fun y : R => x = K.add (K.mul (pw K t ((e' + 1) * K1)) w) (K.mul (pw K l (N + 1)) y))
      (Exists fun w : R => Exists fun y : R => β = K.add (K.mul (pw K t ((e' + 1) * L1)) w) (K.mul (pw K l (N + 1)) y)) :=
  match TExp.t_exp K t F l X Y e' N hG hX inM hin ((e' + 1) * K1) x with
  | Or.inr hx => Or.inl hx
  | Or.inl ⟨j, r, u, w, hj, hu, hx⟩ =>
    match TExp.t_exp K t F l X Y e' N hG hX inM hin ((e' + 1) * L1) β with
    | Or.inr hb => Or.inr hb
    | Or.inl ⟨i, r2, u2, w2, hi, hu2, hb⟩ => by
      exfalso
      obtain ⟨u', y1, hu'⟩ := hout u hu
      obtain ⟨u2', y2, hu2'⟩ := hout u2 hu2
      rw [← hs] at hx hb hu' hu2'
      have hlt : j + i < (e' + 1) * M := by
        rw [← hKL]
        exact lt_sum (e' + 1) j r i r2 K1 L1 hj hi
      exact hval (j + i) _ hlt (prod_pow K t l x β z u u' u2 u2' w w2 y1 y2 j i M s hx hb hu' hu2' hxb)

theorem pw_pw' (a : R) (e : Nat) : ∀ k : Nat, pw K a (e * k) = pw K (pw K a e) k
  | 0 => rfl
  | k + 1 => by
    show pw K a (e * k + e) = K.mul (pw K (pw K a e) k) (pw K a e)
    rw [TVal.pw_add K a (e * k) e, pw_pw' a e k]

/-- with t^e = l F′, a t^(e k)-multiple is an l^k-multiple. -/
theorem pow_t_l (t l F' w : R) (e k : Nat) (hte : pw K t e = K.mul l F') :
    K.mul (pw K t (e * k)) w = K.mul (pw K l k) (K.mul (pw K F' k) w) := by
  rw [pw_pw' K t e k, hte]
  have h : ∀ n : Nat, pw K (K.mul l F') n = K.mul (pw K l n) (pw K F' n) := by
    intro n
    induction n with
    | zero =>
      show K.one = K.mul K.one K.one
      lib_ring
    | succ n ih =>
      show K.mul (pw K (K.mul l F') n) (K.mul l F') = K.mul (K.mul (pw K l n) l) (K.mul (pw K F' n) F')
      rw [ih]
      lib_ring
  rw [h k]
  lib_ring

end

end TDich

#print axioms TDich.lt_sum
#print axioms TDich.prod_pow
#print axioms TDich.dich_or
#print axioms TDich.pw_pw'
#print axioms TDich.pow_t_l
