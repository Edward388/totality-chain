/-
  ym/TripleT — T45, G44 (large-Q side, Lambert link): for a_n = Q^{2n+1},
    (1 − Q²)·L⁺_N = 2·lam(Q², Q, N) ≤ 2(1 − 1/(1+Q)),   L⁺_N = Σ_{n<N} 2a_n/(1+a_n)²,
  so 1 − (1 − Q²)L⁺ ≥ (1 − Q)/(1 + Q) uniformly in N. Lean 4 core only, no axioms.
-/
import ym.TripleCoef
import ym.Lambert
import ym.QBinomBd

namespace TripleT

open YMChain LinkIntegral SU2Char TripleMom TripleCoef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- Lambert term f(x) = (1−q2)·x/(1+x)² -/
def fL (q2 x : R) : R := K.mul (K.mul (K.add K.one (K.neg q2)) x) (K.mul (F.inv (K.add K.one x)) (F.inv (K.add K.one x)))

theorem lam_snoc (q2 : R) : ∀ N x, Lambert.lam K O F q2 x (N + 1) = K.add (Lambert.lam K O F q2 x N) (fL K O F q2 (K.mul (pwR K q2 N) x))
  | 0, x => by
    show K.add (fL K O F q2 x) K.zero = K.add K.zero (fL K O F q2 (K.mul K.one x))
    rw [K.one_mul]; lib_ring
  | N + 1, x => by
    show K.add (fL K O F q2 x) (Lambert.lam K O F q2 (K.mul q2 x) (N + 1))
      = K.add (K.add (fL K O F q2 x) (Lambert.lam K O F q2 (K.mul q2 x) N)) (fL K O F q2 (K.mul (K.mul (pwR K q2 N) q2) x))
    rw [lam_snoc q2 N (K.mul q2 x), show K.mul (K.mul (pwR K q2 N) q2) x = K.mul (pwR K q2 N) (K.mul q2 x) by lib_ring]
    generalize Lambert.lam K O F q2 (K.mul q2 x) N = A; lib_ring

theorem inv_sq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hy : y ≠ K.zero) :
    F.inv (K.mul y y) = K.mul (F.inv y) (F.inv y) := by
  have hyy : K.mul y y ≠ K.zero := by
    intro e
    cases O.le_total K.zero y with
    | inl h => exact hy (O.pos_mul_eq_zero _ _ h hy e)
    | inr h =>
      have hn : O.le K.zero (K.neg y) := by
        have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg y)); rw [show K.add y (K.neg y) = K.zero by lib_ring, K.zero_add] at this; exact this
      have : K.mul (K.neg y) (K.neg y) = K.zero := by rw [show K.mul (K.neg y) (K.neg y) = K.mul y y by lib_ring, e]
      have z := O.pos_mul_eq_zero _ _ hn (fun h0 => hy (by rw [show y = K.neg (K.neg y) by lib_ring, h0]; lib_ring)) this
      exact hy (by rw [show y = K.neg (K.neg y) by lib_ring, z]; lib_ring)
  have i := F.mul_inv y hy
  exact (SU2CharExp.inv_uniq K O F _ _ hyy (by
    rw [show K.mul (K.mul y y) (K.mul (F.inv y) (F.inv y)) = K.mul (K.mul y (F.inv y)) (K.mul y (F.inv y)) by lib_ring, i, K.one_mul])).symm

/-- **Lambert link**: (1 − Q²)·L⁺ = 2·lam(Q², Q, N) -/
theorem link (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) :
    ∀ N, K.mul (K.add K.one (K.neg (K.mul Q Q))) (Lp K O F K.one (aQ K Q) N)
      = K.add (Lambert.lam K O F (K.mul Q Q) Q N) (Lambert.lam K O F (K.mul Q Q) Q N)
  | 0 => by show K.mul _ K.zero = K.add K.zero K.zero; rw [DetChain.mul_zero, K.zero_add]
  | N + 1 => by
    rw [lam_snoc K O F (K.mul Q Q) N Q]
    show K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add (Lp K O F K.one (aQ K Q) N)
        (K.mul (K.add (K.mul K.one (aQ K Q N)) (K.mul K.one (aQ K Q N))) (F.inv (TripleMom.sq K (K.add K.one (K.mul K.one (aQ K Q N))))))) = _
    have ih := link h1 h10 Q hQ N
    have ea : K.mul (pwR K (K.mul Q Q) N) Q = aQ K Q N := by
      unfold aQ; rw [TripleCoef.pw2, show 2 * N + 1 = (N + N) + 1 by lib_nat]; rfl
    rw [ea, K.one_mul]
    have ne : K.add K.one (aQ K Q N) ≠ K.zero := Lambert.pos_ne K O h10 h1 _ (AreaLower.pw_nn K O Q hQ h1 _)
    unfold TripleMom.sq; rw [inv_sq K O F h1 h10 _ ne]
    unfold fL
    rw [show K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add (Lp K O F K.one (aQ K Q) N)
          (K.mul (K.add (aQ K Q N) (aQ K Q N)) (K.mul (F.inv (K.add K.one (aQ K Q N))) (F.inv (K.add K.one (aQ K Q N))))))
        = K.add (K.mul (K.add K.one (K.neg (K.mul Q Q))) (Lp K O F K.one (aQ K Q) N))
          (K.mul (K.add (aQ K Q N) (aQ K Q N)) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.mul (F.inv (K.add K.one (aQ K Q N))) (F.inv (K.add K.one (aQ K Q N)))))) by lib_ring, ih]
    generalize Lambert.lam K O F (K.mul Q Q) Q N = A
    generalize F.inv (K.add K.one (aQ K Q N)) = v
    lib_ring

/-- **uniform margin**: 1 − (1 − Q²)L⁺ ≥ 2/(1+Q) − 1 -/
theorem margin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (N : Nat) :
    O.le (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one))
      (K.add K.one (K.neg (K.mul (K.add K.one (K.neg (K.mul Q Q))) (Lp K O F K.one (aQ K Q) N)))) := by
  rw [link K O F h1 h10 Q hQ0 N]
  have hq20 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have hq21 : O.le (K.mul Q Q) K.one := by
    have := O.mul_le_mul_right _ _ _ hQ1 hQ0; rw [K.one_mul] at this; exact O.le_trans _ _ _ this hQ1
  have L := Lambert.lam_le K O F h10 h1 (K.mul Q Q) hq20 hq21 N Q hQ0
  generalize Lambert.lam K O F (K.mul Q Q) Q N = A at L ⊢
  generalize F.inv (K.add K.one Q) = v at L ⊢
  have s := O.add_le_add _ _ _ _ L L
  have s2 := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add v v) (K.add (K.neg K.one) (K.neg (K.add A A))))) s
  rw [show K.add (K.add (K.add v v) (K.add (K.neg K.one) (K.neg (K.add A A)))) (K.add A A) = K.add (K.add v v) (K.neg K.one) by lib_ring,
    show K.add (K.add (K.add v v) (K.add (K.neg K.one) (K.neg (K.add A A)))) (K.add (K.add K.one (K.neg v)) (K.add K.one (K.neg v)))
      = K.add K.one (K.neg (K.add A A)) by lib_ring] at s2
  exact s2

theorem eN_sq (e : R) (he : K.mul e e = K.one) : ∀ N, K.mul (pwR K e N) (pwR K e N) = K.one
  | 0 => by show K.mul K.one K.one = K.one; rw [K.one_mul]
  | N + 1 => by
    show K.mul (K.mul (pwR K e N) e) (K.mul (pwR K e N) e) = K.one
    rw [show K.mul (K.mul (pwR K e N) e) (K.mul (pwR K e N) e) = K.mul (K.mul (pwR K e N) (pwR K e N)) (K.mul e e) by lib_ring,
      eN_sq e he N, he, K.one_mul]

/-- normalised moments B = εᴺ M₀, A = εᴺ M₂ -/
theorem norm_moments (e : R) (he : K.mul e e = K.one) (a : Nat → R) (hne : ∀ n, TripleMom.sq K (K.add K.one (K.mul e (a n))) ≠ K.zero)
    (N : Nat) :
    K.mul (pwR K e N) (M0 K e (prodC K a N)) = Pp K e a N ∧
      K.mul (pwR K e N) (M2 K e N (prodC K a N)) = K.mul (Pp K e a N) (Lp K O F e a N) := by
  obtain ⟨h0, h2⟩ := moments K O F e he a hne N
  constructor
  · rw [h0, show K.mul (pwR K e N) (K.mul (pwR K e N) (Pp K e a N)) = K.mul (K.mul (pwR K e N) (pwR K e N)) (Pp K e a N) by lib_ring,
      eN_sq K e he N, K.one_mul]
  · rw [h2, show K.mul (pwR K e N) (K.mul (K.mul (pwR K e N) (Pp K e a N)) (Lp K O F e a N))
        = K.mul (K.mul (pwR K e N) (pwR K e N)) (K.mul (Pp K e a N) (Lp K O F e a N)) by lib_ring, eN_sq K e he N, K.one_mul]

/-- 2·T_W in terms of the moments -/
def twoT (Q : R) (N : Nat) : R :=
  let c := prodC K (aQ K Q) N
  let Ap := M2 K K.one N c
  let Am := K.mul (pwR K (K.neg K.one) N) (M2 K (K.neg K.one) N c)
  let Bp := M0 K K.one c
  let Bm := K.mul (pwR K (K.neg K.one) N) (M0 K (K.neg K.one) c)
  K.add (K.add (K.mul (K.mul Q Q) (K.add Ap Am)) (K.neg (K.add Ap (K.neg Am)))) (K.add Bp (K.neg Bm))

/-- **lower bound for 2·T_W**: ≥ P⁺(2/(1+Q) − 1) − P⁻(1 − (1+Q²)L⁻) -/
theorem twoT_lo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQne : Q ≠ K.one) (N : Nat) :
    O.le (K.add (K.mul (Pp K K.one (aQ K Q) N) (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)))
        (K.neg (K.mul (Pp K (K.neg K.one) (aQ K Q) N)
          (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) N)))))))
      (twoT K Q N) := by
  have hep : K.mul K.one K.one = K.one := K.one_mul _
  have hem : K.mul (K.neg K.one) (K.neg K.one) = K.one := by lib_ring
  have a0 : ∀ n, O.le K.zero (aQ K Q n) := fun n => AreaLower.pw_nn K O Q hQ0 h1 _
  have nep : ∀ n, TripleMom.sq K (K.add K.one (K.mul K.one (aQ K Q n))) ≠ K.zero := fun n => by
    unfold TripleMom.sq; rw [K.one_mul]
    intro e
    have ne := Lambert.pos_ne K O h10 h1 _ (a0 n)
    exact ne (O.pos_mul_eq_zero _ _ (Lambert.one_pos K O h1 _ (a0 n)) ne e)
  have nem : ∀ n, TripleMom.sq K (K.add K.one (K.mul (K.neg K.one) (aQ K Q n))) ≠ K.zero := fun n => by
    unfold TripleMom.sq
    have x1 := Tail.pw_le_one K O h1 Q hQ0 hQ1 (2 * n + 1)
    have xne := QBinomBd.pw_ne_one K O h1 Q hQ0 hQ1 hQne (2 * n)
    have y0 : O.le K.zero (K.add K.one (K.mul (K.neg K.one) (aQ K Q n))) := by
      rw [show K.mul (K.neg K.one) (aQ K Q n) = K.neg (aQ K Q n) by lib_ring]; exact QBinomBd.one_sub_nn K O _ x1
    have yne : K.add K.one (K.mul (K.neg K.one) (aQ K Q n)) ≠ K.zero := by
      intro e; apply xne
      show aQ K Q n = K.one
      have : aQ K Q n = K.add K.one (K.neg (K.add K.one (K.mul (K.neg K.one) (aQ K Q n)))) := by lib_ring
      rw [this, e]; lib_ring
    intro e
    exact yne (O.pos_mul_eq_zero _ _ y0 yne e)
  obtain ⟨Bp, Ap⟩ := norm_moments K O F K.one hep (aQ K Q) nep N
  obtain ⟨Bm, Am⟩ := norm_moments K O F (K.neg K.one) hem (aQ K Q) nem N
  have one_pw : ∀ n, pwR K K.one n = K.one := fun n => SU2Strong4D.pw_one K n
  rw [one_pw, K.one_mul] at Bp Ap
  unfold twoT
  show O.le _ (K.add (K.add (K.mul (K.mul Q Q) (K.add (M2 K K.one N (prodC K (aQ K Q) N)) (K.mul (pwR K (K.neg K.one) N) (M2 K (K.neg K.one) N (prodC K (aQ K Q) N)))))
    (K.neg (K.add (M2 K K.one N (prodC K (aQ K Q) N)) (K.neg (K.mul (pwR K (K.neg K.one) N) (M2 K (K.neg K.one) N (prodC K (aQ K Q) N)))))))
    (K.add (M0 K K.one (prodC K (aQ K Q) N)) (K.neg (K.mul (pwR K (K.neg K.one) N) (M0 K (K.neg K.one) (prodC K (aQ K Q) N))))))
  rw [Bp, Ap, Bm, Am]
  have mg := margin K O F h1 h10 Q hQ0 hQ1 N
  have Pp0 : O.le K.zero (Pp K K.one (aQ K Q) N) := by
    have : ∀ M, O.le K.zero (Pp K K.one (aQ K Q) M) := fun M => by
      induction M with
      | zero => exact h1
      | succ M ih => exact O.mul_nonneg _ _ ih (by unfold TripleMom.sq; exact QuatUnit.sq_nn K O _)
    exact this N
  have s := O.mul_le_mul_right _ _ _ mg Pp0
  have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul (Pp K (K.neg K.one) (aQ K Q) N)
    (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) (Lp K O F (K.neg K.one) (aQ K Q) N)))))))
  generalize Pp K K.one (aQ K Q) N = P at s2 ⊢
  generalize Pp K (K.neg K.one) (aQ K Q) N = Pm at s2 ⊢
  generalize Lp K O F K.one (aQ K Q) N = L at s2 ⊢
  generalize Lp K O F (K.neg K.one) (aQ K Q) N = Lm at s2 ⊢
  rw [show K.add (K.mul (K.add K.one (K.neg (K.mul (K.add K.one (K.neg (K.mul Q Q))) L))) P)
        (K.neg (K.mul Pm (K.add K.one (K.neg (K.mul (K.add K.one (K.mul Q Q)) Lm)))))
      = K.add (K.add (K.mul (K.mul Q Q) (K.add (K.mul P L) (K.mul Pm Lm))) (K.neg (K.add (K.mul P L) (K.neg (K.mul Pm Lm)))))
          (K.add P (K.neg Pm)) by lib_ring] at s2
  rw [K.mul_comm (K.add (K.add (F.inv (K.add K.one Q)) (F.inv (K.add K.one Q))) (K.neg K.one)) P] at s2
  exact s2

end TripleT

#print axioms TripleT.link
#print axioms TripleT.margin
#print axioms TripleT.twoT_lo
