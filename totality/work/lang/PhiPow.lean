/-
  lang/PhiPow — T43, cycle 489: **p ≡ 1 (mod n^(a+1)) beyond every bound, for every squarefree n ≥ 2 and every a.**

  Run the squarefree construction at y = x^(n^a), x = n·(B + c + 2)!. A prime r | F has ord_r y = n; then ord_r x = n^(a+1)
  (ord_full: if d = ord_r x is a proper divisor of N = n^(a+1), a prime s | N/d divides n, n = t·s, and x^(n^a·t) = 1 gives
  y^t = 1, so n | t < n). r ∤ x as before, and Fermat gives n^(a+1) | r − 1.
    dv_pow_prime    s prime, s | m^k ⇒ s | m
    no_big          n ≥ 1, n = h·n·s, s ≥ 2 is impossible
    ord_full        ord(x^(n^a)) = n ⇒ ord x = n^(a+1)
    inf_pp          ∀ B ∃ prime p + 1 > B with n^(a+1) | p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiSqInf

namespace PhiSq

open FTAChain ZMod Cheb TwoPrime PhiInv InfSplit

theorem dv_pow_prime (s m : Nat) (hs : ∀ d, Dv d (s + 1 + 1) → d = 1 ∨ d = s + 1 + 1) (hm : 1 ≤ m) :
    ∀ k, Dv (s + 1 + 1) (m ^ k) → Dv (s + 1 + 1) m
  | 0, h => absurd h (dv_one_absurd s)
  | k + 1, h => by
    obtain ⟨u, hu⟩ := le_dest2 1 (m ^ k) (pow_pos' m hm k)
    have h' : Dv (s + 1 + 1) ((u + 1) * m) := by rw [hu]; exact h
    rcases euclid_core s u m hs h' with e | e
    · rw [hu] at e; exact dv_pow_prime s m hs hm k e
    · exact e

theorem no_big (n h s : Nat) (hn : 1 ≤ n) (hs : 2 ≤ s) (e : n = h * n * s) : False := by
  match h, e with
  | 0, e =>
    rw [Nat.zero_mul, Nat.zero_mul] at e
    rw [e] at hn; exact Nat.not_succ_le_zero 0 hn
  | h + 1, e =>
    have h1 : n * 2 ≤ n := by
      calc n * 2 ≤ n * s := Nat.mul_le_mul_left n hs
        _ ≤ (h + 1) * n * s := Nat.mul_le_mul_right s (Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul_right n (Nat.le_add_left 1 h)))
        _ = n := e.symm
    have h2 : n + 1 ≤ n := Nat.le_trans (Nat.add_le_add_left hn n) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) h1)
    exact Nat.not_succ_le_self n h2

theorem ord_full {R : Type} [DecidableEq R] (K : DetChain.CRing R) (x : R) (n a : Nat) (hn : 1 ≤ n)
    (hy : OrdQ.IsOrd K (Frobenius.pw K x (n ^ a)) n) : OrdQ.IsOrd K x (n ^ (a + 1)) := by
  have hN : Frobenius.pw K x (n ^ (a + 1)) = K.one := by
    show Frobenius.pw K x (n ^ a * n) = K.one
    rw [← OrdQ.pw_pw]; exact hy.1
  obtain ⟨N', hN'⟩ := le_dest2 1 (n ^ (a + 1)) (pow_pos' n hn (a + 1))
  rw [← hN'] at hN
  obtain ⟨d, hd, hmin⟩ := Order.ord_exists K x N' hN
  have hO : OrdQ.IsOrd K x (d + 1) := ⟨hd, fun f hf => Order.ord_dvd K x d hd hmin f hf⟩
  obtain ⟨e, he⟩ := hO.2 _ hN
  match e, he with
  | 0, he => rw [Nat.zero_mul] at he; exact Nat.noConfusion he
  | 1, he => rw [show n ^ (a + 1) = d + 1 from hN'.symm.trans (he.trans (Nat.one_mul _))]; exact hO
  | e' + 2, he =>
    exfalso
    obtain ⟨s, hsE, hsmin⟩ := lp_exists e'
    have hspr := lp_prime _ s hsE hsmin
    obtain ⟨g, hg⟩ := hsE
    have hsN : Dv (s + 1 + 1) (n ^ (a + 1)) := ⟨g * (d + 1), by rw [← hN', he, hg]; lib_nat⟩
    obtain ⟨t, ht⟩ := dv_pow_prime s n hspr hn (a + 1) hsN
    -- n^a·t·s = g·s·(d+1), so n^a·t = g·(d+1)
    have hcan : (s + 1 + 1) * (n ^ a * t) = (s + 1 + 1) * (g * (d + 1)) := by
      have e1 : n ^ (a + 1) = n ^ a * n := rfl
      have he2 : n ^ a * (t * (s + 1 + 1)) = (g * (s + 1 + 1)) * (d + 1) := by
        rw [← ht, ← hg, ← e1, ← hN']; exact he
      calc _ = n ^ a * (t * (s + 1 + 1)) := by generalize n ^ a = P; lib_nat
        _ = _ := by rw [he2]; lib_nat
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (s + 1)) hcan
    have hxt : Frobenius.pw K (Frobenius.pw K x (n ^ a)) t = K.one := by
      rw [OrdQ.pw_pw, hc, Nat.mul_comm, ← OrdQ.pw_pw, hd, OrdQ.pw_one1]
    obtain ⟨h, hh⟩ := hy.2 _ hxt
    rw [hh] at ht
    exact no_big n h (s + 1 + 1) hn (Nat.le_add_left 2 s) ht

theorem inf_pp (j : Nat) (L : List Nat) (hG : Good (j :: L)) (a B : Nat) :
    ∃ p, (∀ k, Dv k (p + 1) → k = 1 ∨ k = p + 1) ∧ B < p + 1 ∧ Dv (pr (j :: L) ^ (a + 1)) p := by
  obtain ⟨f, hf⟩ := fac_pos (B + cs L + 2)
  have hxB : ∀ q, 1 ≤ q → q ≤ B + cs L + 2 → Dv q (pr (j :: L) * (f + 1)) := fun q h1 h2 => by
    rw [← hf]; exact dv_mul_left _ _ _ (dv_fac _ q h1 h2)
  have hxA : AllDv (j :: L) (pr (j :: L) * (f + 1)) := by
    rw [Nat.mul_comm]; exact allDv_mul _ _ _ (allDv_pr (j :: L))
  have hx1 : 1 ≤ pr (j :: L) * (f + 1) := Nat.mul_le_mul (pr_pos (j :: L)) (Nat.le_add_left 1 f)
  generalize hxdef : pr (j :: L) * (f + 1) = x at hxB hxA hx1
  have hcx : cs L + 2 ≤ x := by
    obtain ⟨x', hx'⟩ := le_dest2 1 x hx1
    have hd := hxB (cs L + 2) (Nat.le_add_left 1 (cs L + 1)) (Nat.le_add_left _ B)
    rw [← hx'] at hd
    obtain ⟨k, hk⟩ := dv_le _ x' hd
    rw [← hx', ← hk]; exact Nat.le_add_right _ _
  -- y = x^(n^a)
  have hna : 1 ≤ pr (j :: L) ^ a := pow_pos' _ (pr_pos (j :: L)) a
  obtain ⟨E, hE⟩ := le_dest2 1 _ hna
  have hyA : AllDv (j :: L) (x ^ (E + 1)) := allDv_pow E _ _ hxA
  have hxy : Dv x (x ^ (E + 1)) := ⟨x ^ E, rfl⟩
  have hxy' : x ≤ x ^ (E + 1) := pow_ge x hx1 _ (Nat.le_add_left 1 E)
  generalize hydef : x ^ (E + 1) = y at hyA hxy hxy'
  obtain ⟨y'', hy''⟩ := le_dest2 2 y (Nat.le_trans (Nat.le_add_left 2 (cs L)) (Nat.le_trans hcx hxy'))
  rw [← hy''] at hyA
  obtain ⟨F, I, l, _⟩ := sqfree j L hG y'' hyA
  rw [show y'' + 1 + 1 = y from hy''] at I l
  have hy1 : 1 ≤ y := Nat.le_trans hx1 hxy'
  have hC : cs L < y ^ ph j L :=
    Nat.le_trans (Nat.le_add_right (cs L + 1) 1) (Nat.le_trans (Nat.le_trans hcx hxy') (pow_ge y hy1 _ (ph_pos j L)))
  have hF2 := PhiSize.two_le _ _ _ l hC
  obtain ⟨F', hF'⟩ := le_dest2 2 F hF2
  obtain ⟨r, hrF, hmin⟩ := lp_exists F'
  have hpr := lp_prime _ r hrF hmin
  rw [hF'] at hrF
  obtain ⟨hO, hg⟩ := (I r 0 hpr).1 (dv_pow1 _ _ hrF)
  have hn2 : 2 ≤ pr (j :: L) := Nat.le_trans (Nat.le_add_left 2 j) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right (j + 1 + 1) (pr_pos L)))
  obtain ⟨n', hn'⟩ := le_dest2 1 _ (Nat.le_trans (Nat.le_add_left 1 1) hn2)
  have hry : Dv (r + 1 + 1) y → False := fun hd => by
    have hg1 : Dv (r + 1 + 1) (gN y (pr (j :: L))) := dv_base _ 0 _ hg
    rw [← hn', Nat.add_comm n' 1, gN_one] at hg1
    exact dv_one_absurd r (dv_sub (r + 1) (y * gN y n') 1 (dv_trans _ _ _ hd ⟨gN y n', Nat.mul_comm _ _⟩)
      (by rw [Nat.add_comm (y * gN y n') 1]; exact hg1))
  have hrx : Dv (r + 1 + 1) x → False := fun hd => hry (dv_trans _ _ _ hd hxy)
  rcases EveryPrime.nat_even_odd r with ⟨i, hi⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : r + 1 + 1 = 2 := by
      cases hpr 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hrx
    exact hrx (hxB 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 _))
  · subst hm
    have hX0 : emb (ring (2 * m + 1 + 1)) x ≠ (ring (2 * m + 1 + 1)).zero := fun e => hrx (dv_of_emb _ _ e)
    have hXq := Cyclo2l.ferm1 m hpr _ hX0
    rw [← hydef, Cyclo2l.emb_pow, hE] at hO
    have hfull := ord_full (ring (2 * m + 1 + 1)) _ (pr (j :: L)) a (pr_pos (j :: L)) hO
    refine ⟨2 * m + 1 + 1, hpr, ?_, hfull.2 _ hXq⟩
    cases Nat.lt_or_ge B (2 * m + 1 + 1 + 1) with
    | inl h => exact h
    | inr h => exact absurd (hxB _ (Nat.le_add_left 1 _) (Nat.le_trans h (Nat.le_trans (Nat.le_add_right B (cs L)) (Nat.le_add_right _ 2)))) hrx

end PhiSq

#print axioms PhiSq.dv_pow_prime
#print axioms PhiSq.no_big
#print axioms PhiSq.ord_full
#print axioms PhiSq.inf_pp
