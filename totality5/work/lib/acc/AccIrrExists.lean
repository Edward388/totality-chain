/-
  lib/acc/AccIrrExists.lean — T46 shared library (window-5 request IrrExists, steps P6-P8): **over every finite field
  with Q elements there is a monic irreducible polynomial of every degree n >= 1**, in the form of the finite test:
  some h of length n has irrB h = true. Proof (Gauss): if no monic of degree n passes the test, then every monic
  divisor of G0 = x^(Q^n) - x passing the test has degree d < n (AccIrrDeg.deg_le), so divides x^(Q^d) - x
  (AccIrrDeg.fer_Y), hence divides H = prod_(d=1..n-1) (x^(Q^d) - x); since G0 is squarefree (sqf: the Frobenius power
  fixes every element of k[x]/(f^2), but the class of f is nilpotent) induction with Euclid's lemma gives G0 | H, so
  Q^n = deg G0 <= deg H = Q + ... + Q^(n-1) < Q^n.
    sqf                  f^2 does not divide x^(Q^n) - x (deg f >= 1)
    hprod, len_hprod     H as a monic product, deg H = S k = Q + ... + Q^k
    dv_hprod             x^(Q^d) - x | H for 1 <= d <= k
    s_lt                 Q + ... + Q^k < Q^(k+1)
    claim                G | G0 and every tested factor of G divides H  =>  G | H
    no_irr_false         no tested monic of degree n >= 2  =>  False
    exists_irr           exists h, |h| = n and irrB h = true (n >= 1), any finite-field data B
    irr_exists_base      the same over the prime field (baseD q hp).2 (window-5 statement IrrExists)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIrrMonic
import lib.acc.AccFieldTowerD

namespace LibAccIrrExists
open DetChain LibRing LibKumTower LibKumTowerList
open Found.Mot60 (PolT mk polRing)
open PolQuot (Gm QT qred qRing)
open LibAccFFPoly (bField)
open LibAccIrrB (irrB irr_of_irrB)
open LibAccIrrQ (Dv dv_refl dv_trans dv_mul_r dv_mul_l dv_mul_mul dv_of_qred qred_of_dv qred_mul euclid irr_back)
open LibAccIrrMonic (mm monic_mul monic_cofactor xqN len_xq len_mm dv_xq xq_dv)

theorem two_le_pow (Q : Nat) (hQ : 2 ≤ Q) (d : Nat) (hd : 1 ≤ d) : 2 ≤ Q ^ d := by
  obtain ⟨k, hk⟩ := Nat.le.dest hd
  rw [← hk]
  exact Nat.le_trans hQ (Nat.le_trans (Nat.le_of_eq (LibAccIrrDeg.pow_one_eq Q))
    (LibAccIrrDeg.pow_mono Q (Nat.le_trans (Nat.le_succ 1) hQ) 1 k))

theorem as_two (N : Nat) (h : 2 ≤ N) : Exists fun M : Nat => N = M + 2 := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  exact ⟨k, by rw [← hk]; lib_nat⟩

/-- Q + Q^2 + ... + Q^k. -/
def S (Q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => S Q k + Q ^ (k + 1)

theorem s_bound (Q : Nat) (hQ : 2 ≤ Q) : ∀ k, S Q k + Q ≤ Q ^ (k + 1)
  | 0 => by show 0 + Q ≤ 1 * Q; rw [Nat.zero_add, Nat.one_mul]; exact Nat.le_refl Q
  | k + 1 => by
    show S Q k + Q ^ (k + 1) + Q ≤ Q ^ (k + 1) * Q
    have ih := s_bound Q hQ k
    have e : S Q k + Q ^ (k + 1) + Q = (S Q k + Q) + Q ^ (k + 1) := by lib_nat
    rw [e]
    have t1 : (S Q k + Q) + Q ^ (k + 1) ≤ Q ^ (k + 1) + Q ^ (k + 1) := Nat.add_le_add_right ih _
    have t2 : Q ^ (k + 1) + Q ^ (k + 1) = Q ^ (k + 1) * 2 := by generalize Q ^ (k + 1) = a; lib_nat
    rw [t2] at t1
    exact Nat.le_trans t1 (Nat.mul_le_mul (Nat.le_refl _) hQ)

theorem s_lt (Q : Nat) (hQ : 2 ≤ Q) (k : Nat) : S Q k < Q ^ (k + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) hQ) _))
    (s_bound Q hQ k)

section
variable {R : Type} (B : FFData R)

theorem h10 : (bField B).Z.isZ B.K.one = false := LibAccFFPoly.one_isZ B

theorem q2 : 2 ≤ usz B + 1 := Nat.succ_le_succ (LibAccIrrDeg.usz_pos B)

theorem len_xq2 (N : Nat) (h : 2 ≤ N) : (xqN B.K N).length = N := by
  obtain ⟨M, hM⟩ := as_two N h
  rw [hM]
  exact len_xq B.K M

/-- **x^(Q^n) - x is squarefree.** -/
theorem sqf (n M : Nat) (hM : (usz B + 1) ^ n = M + 2) (f : List R) (hf : 1 ≤ f.length)
    (hd : Dv B.K (bField B) ((polRing B.K (bField B).Z).mul (Gm B.K (bField B) f) (Gm B.K (bField B) f))
      (Gm B.K (bField B) (xqN B.K (M + 2)))) : False := by
  have hm := monic_mul B.K (bField B) f f
  rw [← hm] at hd
  have hY := xq_dv B.K (bField B) (mm B.K f f) M hd
  rw [← hM] at hY
  have hall := LibAccIrrFix.fix_Q B (mm B.K f f) n hY
  have e2 : (qRing B.K (bField B) (mm B.K f f)).mul (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f))
      (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f)) = (qRing B.K (bField B) (mm B.K f f)).zero := by
    rw [← qred_mul, ← hm]
    exact qred_of_dv B.K (bField B) _ _ (dv_refl B.K (bField B) _)
  have e3 := hall (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f))
  rw [hM] at e3
  have e4 : pw (qRing B.K (bField B) (mm B.K f f)) (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f)) (M + 2)
      = (qRing B.K (bField B) (mm B.K f f)).zero := by
    show (qRing B.K (bField B) (mm B.K f f)).mul ((qRing B.K (bField B) (mm B.K f f)).mul
      (pw (qRing B.K (bField B) (mm B.K f f)) (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f)) M)
      (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f))) (qred B.K (bField B) (mm B.K f f) (Gm B.K (bField B) f)) = _
    have e5 : ∀ (P : CRing (QT B.K (bField B) (mm B.K f f))) (u e : QT B.K (bField B) (mm B.K f f)),
        P.mul e e = P.zero → P.mul (P.mul u e) e = P.zero := fun P u e h => by
      calc P.mul (P.mul u e) e = P.mul u (P.mul e e) := by lib_ring
        _ = P.mul u P.zero := by rw [h]
        _ = P.zero := by lib_ring
    exact e5 _ _ _ e2
  rw [e4] at e3
  have hdv := dv_of_qred B.K (bField B) (mm B.K f f) _ e3.symm
  obtain ⟨c, hc⟩ := hdv
  obtain ⟨g', hg1, _⟩ := monic_cofactor B.K (bField B) (h10 B) (mm B.K f f) f c hc
  rw [len_mm] at hg1
  have t : f.length + 1 ≤ g'.length + (f.length + f.length) :=
    Nat.le_trans (Nat.add_le_add_left hf f.length) (Nat.le_add_left _ _)
  rw [hg1] at t
  exact absurd t (Nat.not_succ_le_self _)

/-- the product of x^(Q^d) - x for d = 1..k, as lower coefficients of a monic polynomial. -/
def hprod : Nat → List R
  | 0 => []
  | k + 1 => mm B.K (hprod k) (xqN B.K ((usz B + 1) ^ (k + 1)))

theorem len_hprod : ∀ k, (hprod B k).length = S (usz B + 1) k
  | 0 => rfl
  | k + 1 => by
    show (mm B.K (hprod B k) (xqN B.K ((usz B + 1) ^ (k + 1)))).length = S (usz B + 1) k + (usz B + 1) ^ (k + 1)
    rw [len_mm, len_hprod k, len_xq2 B _ (two_le_pow _ (q2 B) (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))]

theorem dv_hprod : ∀ k d, 1 ≤ d → d ≤ k →
    Dv B.K (bField B) (Gm B.K (bField B) (xqN B.K ((usz B + 1) ^ d))) (Gm B.K (bField B) (hprod B k))
  | 0, _, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | k + 1, d, h1, h2 => by
    show Dv B.K (bField B) _ (Gm B.K (bField B) (mm B.K (hprod B k) (xqN B.K ((usz B + 1) ^ (k + 1)))))
    rw [monic_mul]
    cases Nat.eq_or_lt_of_le h2 with
    | inl e => rw [e]; exact dv_mul_l B.K (bField B) _ _ _ (dv_refl B.K (bField B) _)
    | inr hl => exact dv_mul_r B.K (bField B) _ _ _ (dv_hprod k d h1 (Nat.le_of_lt_succ hl))

/-- **the induction**: a divisor G of G0 all of whose tested factors divide H divides H. -/
theorem claim (n M : Nat) (hM : (usz B + 1) ^ n = M + 2) : ∀ (fuel : Nat) (G : List R) (H : PolT B.K (bField B).Z),
    G.length ≤ fuel → Dv B.K (bField B) (Gm B.K (bField B) G) (Gm B.K (bField B) (xqN B.K (M + 2))) →
    (∀ f : List R, 1 ≤ f.length → irrB B.K (bField B) B.els f = true →
      Dv B.K (bField B) (Gm B.K (bField B) f) (Gm B.K (bField B) G) → Dv B.K (bField B) (Gm B.K (bField B) f) H) →
    Dv B.K (bField B) (Gm B.K (bField B) G) H
  | fuel, [], H, _, _, _ => ⟨H, by
      show H = (polRing B.K (bField B).Z).mul (polRing B.K (bField B).Z).one H
      generalize H = u; lib_ring⟩
  | 0, _ :: _, _, hl, _, _ => absurd hl (Nat.not_succ_le_zero _)
  | fuel + 1, a :: G', H, hl, hG, hH => by
    obtain ⟨f, f1, _, f3, f4⟩ := LibAccIrrFactor.has_factor B.K (bField B) B.els (h10 B) (G'.length + 1) (a :: G')
      (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨c, hc⟩ := f4
    obtain ⟨g', hg1, hg2⟩ := monic_cofactor B.K (bField B) (h10 B) f (a :: G') c hc
    have hGe : Gm B.K (bField B) (a :: G') = (polRing B.K (bField B).Z).mul (Gm B.K (bField B) f) (Gm B.K (bField B) g') := by
      rw [hc, hg2]
    obtain ⟨H', hH'⟩ := hH f f1 f3 ⟨c, hc⟩
    have gG : Dv B.K (bField B) (Gm B.K (bField B) g') (Gm B.K (bField B) (a :: G')) := ⟨Gm B.K (bField B) f, by
      rw [hGe]; generalize Gm B.K (bField B) f = u; generalize Gm B.K (bField B) g' = v; lib_ring⟩
    have hg0 := dv_trans B.K (bField B) _ _ _ gG hG
    have hH2 : ∀ g : List R, 1 ≤ g.length → irrB B.K (bField B) B.els g = true →
        Dv B.K (bField B) (Gm B.K (bField B) g) (Gm B.K (bField B) g') → Dv B.K (bField B) (Gm B.K (bField B) g) H' :=
      fun g g1 g3 gd => by
        have gH := hH g g1 g3 (dv_trans B.K (bField B) _ _ _ gd gG)
        rw [hH'] at gH
        cases euclid B.K (bField B) g (irr_of_irrB B.K (bField B) B.els B.comp g g3) _ _ gH with
        | inr e => exact e
        | inl e =>
          have fg := irr_back B.K (bField B) (h10 B) f g (irr_of_irrB B.K (bField B) B.els B.comp f f3) g1 e
          have ff : Dv B.K (bField B) ((polRing B.K (bField B).Z).mul (Gm B.K (bField B) f) (Gm B.K (bField B) f))
              (Gm B.K (bField B) (a :: G')) := by
            rw [hGe]
            exact dv_mul_mul B.K (bField B) _ _ _ _ (dv_refl B.K (bField B) _) (dv_trans B.K (bField B) _ _ _ fg gd)
          exact (sqf B n M hM f f1 (dv_trans B.K (bField B) _ _ _ ff hG)).elim
    have hlen : g'.length ≤ fuel := by
      have t : g'.length + 1 ≤ G'.length + 1 := by
        have e : G'.length + 1 = g'.length + f.length := hg1.symm
        rw [e]; exact Nat.add_le_add_left f1 _
      exact Nat.le_trans (Nat.le_of_succ_le_succ t) (Nat.le_of_succ_le_succ hl)
    obtain ⟨w, hw⟩ := claim n M hM fuel g' H' hlen hg0 hH2
    refine ⟨w, ?_⟩
    rw [hH', hw, hGe]
    generalize Gm B.K (bField B) f = u
    generalize Gm B.K (bField B) g' = v
    lib_ring

/-- **no tested monic of degree n >= 2 is impossible.** -/
theorem no_irr_false (k : Nat) (hno : ∀ f : List R, f.length = k + 2 → irrB B.K (bField B) B.els f = false) : False := by
  have hQ := q2 B
  obtain ⟨M, hM⟩ := as_two _ (two_le_pow _ hQ (k + 2) (Nat.succ_le_succ (Nat.zero_le _)))
  have hH : ∀ f : List R, 1 ≤ f.length → irrB B.K (bField B) B.els f = true →
      Dv B.K (bField B) (Gm B.K (bField B) f) (Gm B.K (bField B) (xqN B.K (M + 2))) →
      Dv B.K (bField B) (Gm B.K (bField B) f) (Gm B.K (bField B) (hprod B (k + 1))) := fun f f1 f3 fd => by
    have hI := irr_of_irrB B.K (bField B) B.els B.comp f f3
    have hY := xq_dv B.K (bField B) f M fd
    rw [← hM] at hY
    have hle := LibAccIrrDeg.deg_le B f hI f1 (k + 2) (Nat.succ_le_succ (Nat.zero_le _)) hY
    have hlt : f.length ≤ k + 1 := by
      cases Nat.eq_or_lt_of_le hle with
      | inl e =>
        have := hno f e
        rw [f3] at this
        exact nomatch this
      | inr l => exact Nat.le_of_lt_succ l
    have hF := LibAccIrrDeg.fer_Y B f hI f1
    obtain ⟨Mf, hMf⟩ := as_two _ (two_le_pow _ hQ f.length f1)
    rw [hMf] at hF
    have d1 := dv_xq B.K (bField B) f Mf hF
    rw [← hMf] at d1
    exact dv_trans B.K (bField B) _ _ _ d1 (dv_hprod B (k + 1) f.length f1 hlt)
  have hd := claim B (k + 2) M hM _ (xqN B.K (M + 2)) _ (Nat.le_refl _) (dv_refl B.K (bField B) _) hH
  obtain ⟨c, hc⟩ := hd
  obtain ⟨g', hg1, _⟩ := monic_cofactor B.K (bField B) (h10 B) (xqN B.K (M + 2)) (hprod B (k + 1)) c hc
  rw [len_xq, len_hprod, ← hM] at hg1
  have t := s_lt (usz B + 1) hQ (k + 1)
  rw [← hg1] at t
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) t) (Nat.lt_irrefl _)

theorem search (V : List (List R)) : ∀ W : List (List R), (∀ v, v ∈ W → v ∈ V) →
    (Exists fun h : List R => h ∈ V ∧ irrB B.K (bField B) B.els h = true) ∨
    (∀ h : List R, h ∈ W → irrB B.K (bField B) B.els h = false)
  | [], _ => Or.inr (fun _ hm => absurd hm List.not_mem_nil)
  | w :: W, hW => by
    cases e : irrB B.K (bField B) B.els w with
    | true => exact Or.inl ⟨w, hW w (List.Mem.head W), e⟩
    | false =>
      cases search V W (fun v hv => hW v (List.Mem.tail w hv)) with
      | inl r => exact Or.inl r
      | inr r =>
        refine Or.inr (fun h hm => ?_)
        cases hm with
        | head => exact e
        | tail _ hm' => exact r h hm'

/-- **IrrExists**: over finite-field data B there is a monic of every degree n >= 1 passing the irreducibility test. -/
theorem exists_irr (n : Nat) (hn : 1 ≤ n) :
    Exists fun h : List R => h.length = n ∧ irrB B.K (bField B) B.els h = true := by
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  cases k with
  | zero => exact ⟨[B.K.zero], hk, rfl⟩
  | succ k =>
    have hn2 : n = k + 2 := by rw [← hk]; lib_nat
    cases search B (LibAccQElems.vecs B.els n) (LibAccQElems.vecs B.els n) (fun _ h => h) with
    | inl r =>
      obtain ⟨h, hm, hb⟩ := r
      exact ⟨h, LibAccQElems.mem_len B.els n h hm, hb⟩
    | inr r =>
      refine (no_irr_false B k (fun f hf => ?_)).elim
      have hm := LibAccQElems.mem_vecs B.els B.comp f
      rw [hf, ← hn2] at hm
      exact r f hm

end

/-- **IrrExists over the prime field** (window-5 request, statement as asked). -/
theorem irr_exists_base (q : Nat) (hp : LibZp.Prime1 q) (n : Nat) (hn : 1 ≤ n) :
    Exists fun h : List (LibAccFieldTowerD.baseD q hp).1 => h.length = n ∧
      irrB (LibAccFieldTowerD.baseD q hp).2.K (bField (LibAccFieldTowerD.baseD q hp).2) (LibAccFieldTowerD.baseD q hp).2.els h = true :=
  exists_irr (LibAccFieldTowerD.baseD q hp).2 n hn

end LibAccIrrExists

#print axioms LibAccIrrExists.two_le_pow
#print axioms LibAccIrrExists.as_two
#print axioms LibAccIrrExists.s_bound
#print axioms LibAccIrrExists.s_lt
#print axioms LibAccIrrExists.h10
#print axioms LibAccIrrExists.q2
#print axioms LibAccIrrExists.len_xq2
#print axioms LibAccIrrExists.sqf
#print axioms LibAccIrrExists.len_hprod
#print axioms LibAccIrrExists.dv_hprod
#print axioms LibAccIrrExists.claim
#print axioms LibAccIrrExists.no_irr_false
#print axioms LibAccIrrExists.search
#print axioms LibAccIrrExists.exists_irr
#print axioms LibAccIrrExists.irr_exists_base
