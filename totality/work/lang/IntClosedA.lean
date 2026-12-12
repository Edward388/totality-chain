/-
  lang/IntClosedA — Dedekind's condition makes the layer integrally closed at ℓ (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-d2), in an abstract commutative ring R (later R = ℤ[y]/(G), t = φ(θ)). Assume
      t^(e′+1) + ℓ F = 0,   F U0 + t V0 = 1 + ℓ W0              (G = φ^e + ℓ F with φ̄ ∤ F̄)
      a test inM for (ℓ, t): inM z = true ⇒ z ∈ (ℓ, t);  inM z = false ⇒ z U + t V = 1 + ℓ W
      ℓ x = 0 ⇒ x = 0,   1 ∉ ℓ R.
  If z/ℓ is integral, in the homogenised form Q(z) = z^n + c_0 ℓ z^(n−1) + … + c_(n−1) ℓ^n = ℓ^n c (n ≥ 1;
  lang/HomVal.hq), then z ∈ ℓ R (int_closed). Proof: expand z = t^j u + ℓ^(n+1) w (lang/TExp). If j ≥ e, z ∈ ℓR.
  If j < e, lang/HomVal gives t^(jn) v = ℓ^(n+1) D with v a residue unit, so t^(jn) ∈ ℓ^(n+1) R; multiplying by
  t^((e−j)n) gives ℓ^n (−F)^n ∈ ℓ^(n+1) R, hence (−F)^n ∈ ℓ R, while F is a unit modulo ℓ: 1 ∈ ℓ R.
    RU, ru_one, ru_mul, ru_pow, ru_add_t, cancel_pow, one_pw', zero_add', sub_eq, finish, contra, int_closed
  Lean 4 core plus lang/TExp, lang/HomVal; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TExp
import lang.HomVal
import lib.RingTac
import lib.Semi

namespace IntClosedA

open DetChain LibRing UnitNil HomVal

section
variable {R : Type} (K : CRing R)

/-- a unit modulo (ℓ, t). -/
abbrev RU (t l a : R) : Prop :=
  Exists fun U : R => Exists fun V : R => Exists fun W : R =>
    K.add (K.mul a U) (K.mul t V) = K.add K.one (K.mul l W)

theorem ru_one (t l : R) : RU K t l K.one := ⟨K.one, K.zero, K.zero, by lib_ring⟩

theorem ru_mul (t l a b : R) (ha : RU K t l a) (hb : RU K t l b) : RU K t l (K.mul a b) := by
  obtain ⟨U1, V1, W1, h1⟩ := ha
  obtain ⟨U2, V2, W2, h2⟩ := hb
  have e1 : K.mul a U1 = K.add (K.add K.one (K.mul l W1)) (K.neg (K.mul t V1)) := by
    calc K.mul a U1 = K.add (K.add (K.mul a U1) (K.mul t V1)) (K.neg (K.mul t V1)) := by lib_ring
      _ = _ := by rw [h1]
  have e2 : K.mul b U2 = K.add (K.add K.one (K.mul l W2)) (K.neg (K.mul t V2)) := by
    calc K.mul b U2 = K.add (K.add (K.mul b U2) (K.mul t V2)) (K.neg (K.mul t V2)) := by lib_ring
      _ = _ := by rw [h2]
  refine ⟨K.mul U1 U2, K.add (K.add (K.add V1 V2) (K.add (K.mul (K.mul l W1) V2) (K.mul (K.mul l W2) V1)))
    (K.neg (K.mul (K.mul t V1) V2)), K.add (K.add W1 W2) (K.mul (K.mul l W1) W2), ?_⟩
  calc K.add (K.mul (K.mul a b) (K.mul U1 U2)) (K.mul t (K.add (K.add (K.add V1 V2)
        (K.add (K.mul (K.mul l W1) V2) (K.mul (K.mul l W2) V1))) (K.neg (K.mul (K.mul t V1) V2))))
      = K.add (K.mul (K.mul a U1) (K.mul b U2)) (K.mul t (K.add (K.add (K.add V1 V2)
        (K.add (K.mul (K.mul l W1) V2) (K.mul (K.mul l W2) V1))) (K.neg (K.mul (K.mul t V1) V2)))) := by lib_ring
    _ = K.add (K.mul (K.add (K.add K.one (K.mul l W1)) (K.neg (K.mul t V1)))
          (K.add (K.add K.one (K.mul l W2)) (K.neg (K.mul t V2)))) (K.mul t (K.add (K.add (K.add V1 V2)
        (K.add (K.mul (K.mul l W1) V2) (K.mul (K.mul l W2) V1))) (K.neg (K.mul (K.mul t V1) V2)))) := by
      rw [e1, e2]
    _ = _ := by lib_ring

theorem ru_pow (t l a : R) (ha : RU K t l a) : ∀ n, RU K t l (pw K a n)
  | 0 => ru_one K t l
  | n + 1 => ru_mul K t l _ _ (ru_pow t l a ha n) ha

theorem ru_add_t (t l a s : R) (ha : RU K t l a) : RU K t l (K.add a (K.mul t s)) := by
  obtain ⟨U, V, W, h⟩ := ha
  refine ⟨U, K.add V (K.neg (K.mul s U)), W, ?_⟩
  rw [← h]
  lib_ring

theorem cancel_pow (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) :
    ∀ n (x : R), K.mul (pw K l n) x = K.zero → x = K.zero
  | 0, x, h => by
    have e : K.mul K.one x = x := by lib_ring
    exact e.symm.trans h
  | n + 1, x, h => by
    have e : K.mul (pw K l n) (K.mul l x) = K.zero := by
      rw [← h]
      show K.mul (pw K l n) (K.mul l x) = K.mul (K.mul (pw K l n) l) x
      lib_ring
    exact hnzd x (cancel_pow l hnzd n _ e)

theorem one_pw' : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [one_pw' n]
    lib_ring

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (zero_add' n)

theorem sub_eq (a b c : R) (h : K.add a c = b) : a = K.add b (K.neg c) := by
  rw [← h]
  lib_ring

theorem finish (T v L D X' Y' : R) (hX' : K.mul v X' = K.add K.one (K.mul L Y')) (hD : K.mul T v = K.mul L D) :
    T = K.mul L (K.add (K.mul D X') (K.neg (K.mul T Y'))) := by
  calc T = K.add (K.mul T (K.add K.one (K.mul L Y'))) (K.neg (K.mul T (K.mul L Y'))) := by lib_ring
    _ = K.add (K.mul T (K.mul v X')) (K.neg (K.mul T (K.mul L Y'))) := by rw [hX']
    _ = K.add (K.mul (K.mul T v) X') (K.neg (K.mul T (K.mul L Y'))) := by lib_ring
    _ = K.add (K.mul (K.mul L D) X') (K.neg (K.mul T (K.mul L Y'))) := by rw [hD]
    _ = K.mul L (K.add (K.mul D X') (K.neg (K.mul T Y'))) := by lib_ring

/-- **t^(j n) ∈ ℓ^(n+1) R with j < e is impossible.** -/
theorem contra (t F l X Y Q : R) (e' j r n' : Nat) (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hX : K.mul F X = K.add K.one (K.mul (pw K l (n' + 1)) Y)) (hk : j + r + 1 = e' + 1)
    (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) (h1 : ∀ a, K.one = K.mul l a → False)
    (hq : pw K t (j * (n' + 1)) = K.mul (pw K l (n' + 1 + 1)) Q) : False := by
  have ht : pw K t (e' + 1) = K.mul l (K.neg F) := by
    rw [sub_eq K (pw K t (e' + 1)) K.zero (K.mul l F) hG]
    lib_ring
  have hfull : pw K t ((j + r + 1) * (n' + 1)) = K.mul (pw K l (n' + 1)) (pw K (K.neg F) (n' + 1)) := by
    rw [hk, ← pw_pw, ht, pw_mul']
  have hsplit : (j + r + 1) * (n' + 1) = j * (n' + 1) + (r + 1) * (n' + 1) := by lib_nat
  have h2 : K.mul (pw K l (n' + 1))
      (K.add (pw K (K.neg F) (n' + 1)) (K.neg (K.mul l (K.mul Q (pw K t ((r + 1) * (n' + 1))))))) = K.zero := by
    have e := hfull
    rw [hsplit, pw_add' K t (j * (n' + 1)) ((r + 1) * (n' + 1)), hq] at e
    have e' : K.mul (pw K l (n' + 1)) (pw K (K.neg F) (n' + 1))
        = K.mul (K.mul (K.mul (pw K l (n' + 1)) l) Q) (pw K t ((r + 1) * (n' + 1))) := e.symm
    calc K.mul (pw K l (n' + 1))
          (K.add (pw K (K.neg F) (n' + 1)) (K.neg (K.mul l (K.mul Q (pw K t ((r + 1) * (n' + 1)))))))
        = K.add (K.mul (pw K l (n' + 1)) (pw K (K.neg F) (n' + 1)))
            (K.neg (K.mul (K.mul (K.mul (pw K l (n' + 1)) l) Q) (pw K t ((r + 1) * (n' + 1))))) := by lib_ring
      _ = K.add (K.mul (K.mul (K.mul (pw K l (n' + 1)) l) Q) (pw K t ((r + 1) * (n' + 1))))
            (K.neg (K.mul (K.mul (K.mul (pw K l (n' + 1)) l) Q) (pw K t ((r + 1) * (n' + 1))))) := by rw [e']
      _ = K.zero := by lib_ring
  have h3 := cancel_pow K l hnzd (n' + 1) _ h2
  have h4 : pw K (K.neg F) (n' + 1) = K.mul l (K.mul Q (pw K t ((r + 1) * (n' + 1)))) := by
    rw [sub_eq K (pw K (K.neg F) (n' + 1)) K.zero (K.neg (K.mul l (K.mul Q (pw K t ((r + 1) * (n' + 1)))))) h3]
    lib_ring
  obtain ⟨Z, hZ⟩ := bin_l K K.one (K.mul (pw K l n') Y) l (n' + 1)
  have h5 : pw K (K.mul F X) (n' + 1) = K.add K.one (K.mul l Z) := by
    have hY : K.mul (pw K l (n' + 1)) Y = K.mul l (K.mul (pw K l n') Y) := by
      show K.mul (K.mul (pw K l n') l) Y = K.mul l (K.mul (pw K l n') Y)
      lib_ring
    rw [hX, hY, hZ, one_pw' K (n' + 1)]
  have h6 : pw K (K.mul F X) (n' + 1) = K.mul (pw K (K.neg F) (n' + 1)) (pw K (K.neg X) (n' + 1)) := by
    have hFX : K.mul (K.neg F) (K.neg X) = K.mul F X := by lib_ring
    rw [← pw_mul', hFX]
  rw [h6, h4] at h5
  exact h1 (K.add (K.mul (K.mul Q (pw K t ((r + 1) * (n' + 1)))) (pw K (K.neg X) (n' + 1))) (K.neg Z)) (by
    rw [sub_eq K K.one (K.mul (K.mul l (K.mul Q (pw K t ((r + 1) * (n' + 1))))) (pw K (K.neg X) (n' + 1)))
      (K.mul l Z) h5.symm]
    lib_ring)

/-- **Dedekind's condition: z/ℓ integral ⇒ z ∈ ℓ R.** -/
theorem int_closed (t F l U0 V0 W0 z c c0 : R) (e' : Nat) (cs : List R)
    (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hBF : K.add (K.mul F U0) (K.mul t V0) = K.add K.one (K.mul l W0)) (inM : R → Bool)
    (hin : ∀ z, inM z = true → Exists fun a : R => Exists fun b : R => z = K.add (K.mul l a) (K.mul t b))
    (hout : ∀ z, inM z = false → RU K t l z)
    (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) (h1 : ∀ a, K.one = K.mul l a → False)
    (hint : hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c) :
    Exists fun a : R => z = K.mul l a := by
  obtain ⟨X, Y, hX⟩ := unit_ded K t F U0 V0 W0 l (e' + 1) hG hBF (cs.length + 1)
  cases TExp.t_exp K t F l X Y e' (cs.length + 1) hG hX inM hin (e' + 1) z with
  | inr hr =>
    obtain ⟨w, y, hz⟩ := hr
    refine ⟨K.add (K.neg (K.mul F w)) (K.mul (pw K l (cs.length + 1)) y), ?_⟩
    have ht : pw K t (e' + 1) = K.neg (K.mul l F) := by
      rw [sub_eq K (pw K t (e' + 1)) K.zero (K.mul l F) hG]
      lib_ring
    rw [hz, ht]
    show K.add (K.mul (K.neg (K.mul l F)) w) (K.mul (K.mul (pw K l (cs.length + 1)) l) y) = _
    lib_ring
  | inl hl0 =>
    obtain ⟨j, r, u, w, hk, hu, hz⟩ := hl0
    exfalso
    have hl : l = K.add (K.mul (pw K t (j + r + 1)) (K.neg X)) (K.mul (pw K l (cs.length + 1 + 1)) (K.neg Y)) := by
      rw [hk]
      refine (PiDiv.ell_in_t K t F l X Y e' (cs.length + 1) hG hX).trans ?_
      show _ = K.add (K.mul (K.mul (pw K t e') t) (K.neg X)) _
      lib_ring
    have h0 : Exists fun A : R => Exists fun B : R =>
        K.one = K.add (K.mul (pw K t (j * 0)) (K.add (pw K u 0) (K.mul t A))) (K.mul (pw K l (cs.length + 1 + 1)) B) :=
      ⟨K.zero, K.zero, by
        show K.one = K.add (K.mul K.one (K.add K.one (K.mul t K.zero))) (K.mul (pw K l (cs.length + 1 + 1)) K.zero)
        lib_ring⟩
    obtain ⟨A, B, hAB⟩ := hom_val K z u w t l (pw K l (cs.length + 1 + 1)) (K.neg X) (K.neg Y) j r hz hl
      (c0 :: cs) 0 K.one h0
    rw [show 0 + (c0 :: cs).length = cs.length + 1 from zero_add' (cs.length + 1), hint] at hAB
    obtain ⟨Z, hZ⟩ := lpow K t l (pw K l (cs.length + 1 + 1)) (K.neg X) (K.neg Y) (j + r + 1) hl (cs.length + 1)
    rw [hZ, exp_eq, pw_add' K t (j * cs.length + j + 1) (r * (cs.length + 1) + cs.length),
      pw_add' K t (j * cs.length + j) 1] at hAB
    have hv : RU K t l (K.add (pw K u (cs.length + 1))
        (K.mul t (K.add A (K.neg (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c))))) :=
      ru_add_t K t l _ _ (ru_pow K t l u (hout u hu) (cs.length + 1))
    obtain ⟨U, V, W, hUVW⟩ := hv
    obtain ⟨X', Y', hX'⟩ := PiDiv.unit_res K t F _ U V W l (e' + 1) hG hUVW (cs.length + 1 + 1)
    refine contra K t F l X Y (K.add (K.mul (K.add (K.mul Z c) (K.neg B)) X')
      (K.neg (K.mul (pw K t (j * (cs.length + 1))) Y'))) e' j r cs.length hG hX hk hnzd h1 ?_
    have hD : K.mul (pw K t (j * (cs.length + 1))) (K.add (pw K u (cs.length + 1))
        (K.mul t (K.add A (K.neg (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c)))))
        = K.mul (pw K l (cs.length + 1 + 1)) (K.add (K.mul Z c) (K.neg B)) := by
      have e := hAB
      calc K.mul (pw K t (j * (cs.length + 1))) (K.add (pw K u (cs.length + 1))
            (K.mul t (K.add A (K.neg (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c)))))
          = K.add (K.add (K.mul (pw K t (j * (cs.length + 1))) (K.add (pw K u (cs.length + 1)) (K.mul t A)))
              (K.mul (pw K l (cs.length + 1 + 1)) B))
            (K.neg (K.add (K.mul (pw K t (j * (cs.length + 1)))
              (K.mul t (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c)))
              (K.mul (pw K l (cs.length + 1 + 1)) B))) := by lib_ring
        _ = K.add (K.mul (K.add (K.mul (K.mul (K.mul (pw K t (j * cs.length + j)) (pw K t 1))
                (pw K t (r * (cs.length + 1) + cs.length))) (pw K (K.neg X) (cs.length + 1)))
                (K.mul (pw K l (cs.length + 1 + 1)) Z)) c)
            (K.neg (K.add (K.mul (pw K t (j * (cs.length + 1)))
              (K.mul t (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c)))
              (K.mul (pw K l (cs.length + 1 + 1)) B))) := by rw [← e]
        _ = _ := by
          show K.add (K.mul (K.add (K.mul (K.mul (K.mul (pw K t (j * (cs.length + 1))) (K.mul K.one t))
                (pw K t (r * (cs.length + 1) + cs.length))) (pw K (K.neg X) (cs.length + 1)))
                (K.mul (pw K l (cs.length + 1 + 1)) Z)) c)
            (K.neg (K.add (K.mul (pw K t (j * (cs.length + 1)))
              (K.mul t (K.mul (K.mul (pw K t (r * (cs.length + 1) + cs.length)) (pw K (K.neg X) (cs.length + 1))) c)))
              (K.mul (pw K l (cs.length + 1 + 1)) B))) = _
          lib_ring
    exact finish K _ _ _ _ _ _ hX' hD

end

end IntClosedA

#print axioms IntClosedA.RU
#print axioms IntClosedA.ru_one
#print axioms IntClosedA.ru_mul
#print axioms IntClosedA.ru_pow
#print axioms IntClosedA.ru_add_t
#print axioms IntClosedA.cancel_pow
#print axioms IntClosedA.one_pw'
#print axioms IntClosedA.zero_add'
#print axioms IntClosedA.sub_eq
#print axioms IntClosedA.finish
#print axioms IntClosedA.contra
#print axioms IntClosedA.int_closed
