/-
  lib/DsumDk.lean — T46 shared library, cycle 711 (G586–G589 via the D_k recursion): D_k of a block diagonal and multiplicativity of c_k (any A, B, k).

    minor_dsum   j < n+1 ⇒ minor (A ⊕_{n+1} B) j = (minor A j) ⊕_n B   (within size)
    D_dsum       D_k(A₁ ⊕ A₂, B₁ ⊕ B₂) = Σ_{a+b=k} D_a(A₁, B₁) D_b(A₂, B₂)
    c_dsum_all   c_k(A ⊕ B) = Σ_{a+b=k} c_a(A) c_b(B)
  Lean 4 core only, no axioms.
-/
import lib.DsumCoefAll

namespace LibDsumDk
open DetChain LibRing LibSum LibDet LibEsymConv LibDsumPow LibRowSubsets

variable {R : Type} (K : CRing R)

theorem minor_dsum (A B : Nat → Nat → R) (n j : Nat) (hj : j < n + 1) (i c : Nat) :
    minor (LibEulerSum.dsum K A B (n + 1)) j i c = LibEulerSum.dsum K (minor A j) B n i c := by
  show LibEulerSum.dsum K A B (n + 1) (i + 1) (cond (Nat.blt c j) c (c + 1)) = _
  cases Nat.lt_or_ge i n with
  | inl hi =>
    cases Nat.lt_or_ge c n with
    | inl hc =>
      have hcol : cond (Nat.blt c j) c (c + 1) < n + 1 := by
        cases Nat.lt_or_ge c j with
        | inl h => rw [blt_true h]; exact Nat.lt_succ_of_lt hc
        | inr h => rw [blt_false h]; exact Nat.succ_lt_succ hc
      rw [dsum_lo K A B (n + 1) _ _ (Nat.succ_lt_succ hi) hcol, dsum_lo K (minor A j) B n i c hi hc]; rfl
    | inr hc =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hc
      rw [blt_false (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_add_right n u))]
      show LibEulerSum.dsum K A B (n + 1) (i + 1) (n + u + 1) = _
      rw [show n + u + 1 = (n + 1) + u by rw [Nat.succ_add],
        dsum_lohi K A B (n + 1) (i + 1) u (Nat.succ_lt_succ hi), dsum_lohi K (minor A j) B n i u hi]
  | inr hi =>
    obtain ⟨t, rfl⟩ := LibNatSub.le_ex hi
    rw [show n + t + 1 = (n + 1) + t by rw [Nat.succ_add]]
    cases Nat.lt_or_ge c n with
    | inl hc =>
      have hcol : cond (Nat.blt c j) c (c + 1) < n + 1 := by
        cases Nat.lt_or_ge c j with
        | inl h => rw [blt_true h]; exact Nat.lt_succ_of_lt hc
        | inr h => rw [blt_false h]; exact Nat.succ_lt_succ hc
      rw [dsum_hilo K A B (n + 1) t _ hcol, dsum_hilo K (minor A j) B n t c hc]
    | inr hc =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hc
      rw [blt_false (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_add_right n u))]
      show LibEulerSum.dsum K A B (n + 1) (n + 1 + t) (n + u + 1) = _
      rw [show n + u + 1 = (n + 1) + u by rw [Nat.succ_add], dsum_hi, dsum_hi]

theorem sum_trunc (n : Nat) (f : Nat → R) (h : ∀ j, n ≤ j → f j = K.zero) : ∀ m, sum (toSemi K) f (rng (n + m)) = sum (toSemi K) f (rng n)
  | 0 => rfl
  | m + 1 => by
    show sum (toSemi K) f (rng ((n + m) + 1)) = _
    rw [LibSum.sum_rng_succ, sum_trunc n f h m, h (n + m) (Nat.le_add_right n m)]
    show K.add _ K.zero = _; generalize sum (toSemi K) f (rng n) = x; lib_ring

theorem rconv_sum (g : Nat → R) (k : Nat) (F : Nat → Nat → R) : ∀ l : List Nat,
    rconv K (fun a => sum (toSemi K) (fun j => F j a) l) g k = sum (toSemi K) (fun j => rconv K (F j) g k) l
  | [] => rconv_zero_left K g k _ (fun _ => rfl)
  | j :: l => by
    show rconv K (fun a => K.add (F j a) (sum (toSemi K) (fun j => F j a) l)) g k = K.add (rconv K (F j) g k) _
    rw [rconv_add, rconv_sum g k F l]

/-- **D_k(A₁ ⊕ A₂, B₁ ⊕ B₂) = Σ_{a+b=k} D_a(A₁,B₁) D_b(A₂,B₂).** -/
theorem D_dsum (m : Nat) : ∀ (n k : Nat) (A1 A2 B1 B2 : Nat → Nat → R),
    LibDetPoly.Dn K (n + m) (LibEulerSum.dsum K A1 A2 n) (LibEulerSum.dsum K B1 B2 n) K.zero k
      = rconv K (fun a => LibDetPoly.Dn K n A1 B1 K.zero a) (fun b => LibDetPoly.Dn K m A2 B2 K.zero b) k
  | 0, k, A1, A2, B1, B2 => by
    rw [rconv_one K _ _ rfl (fun i => rfl), Nat.zero_add]
    exact LibCharCoef.D_ext K m k _ _ _ _ K.zero (fun i j _ _ => rfl) (fun i j _ _ => rfl)
  | n + 1, 0, A1, A2, B1, B2 => by
    show LibDetPoly.D K 0 (n + 1 + m) _ _ K.zero = K.mul (LibDetPoly.D K 0 (n + 1) A1 B1 K.zero) (LibDetPoly.D K 0 m A2 B2 K.zero)
    rw [LibDetPoly.D_zero, LibDetPoly.D_zero, LibDetPoly.D_zero]
    have e : ∀ (N : Nat) (X Y : Nat → Nat → R), det K N (LibDetPert.pl K X Y K.zero) = det K N X :=
      fun N X Y => det_ext K N _ _ (fun i j _ _ => by show K.add (X i j) (K.mul K.zero (Y i j)) = X i j; lib_ring)
    rw [e, e, e]
    exact LibDsumDet.det_dsum K A1 A2 (n + 1) m
  | n + 1, k + 1, A1, A2, B1, B2 => by
    let G : Nat → R := fun b => LibDetPoly.Dn K m A2 B2 K.zero b
    let T : Nat → Nat → R := fun j a => LibDetPoly.Dn K n (minor A1 j) (minor B1 j) K.zero a
    -- left side: after first-row expansion, terms j ≥ n+1 are 0, terms j < n+1 use the induction hypothesis
    have hL : LibDetPoly.Dn K (n + 1 + m) (LibEulerSum.dsum K A1 A2 (n + 1)) (LibEulerSum.dsum K B1 B2 (n + 1)) K.zero (k + 1)
        = sum (toSemi K) (fun j => K.mul (sg K j) (K.add (K.mul (B1 0 j) (rconv K (T j) G k))
            (K.mul (A1 0 j) (K.add (K.mul (T j 0) (G (k + 1))) (rconv K (fun a => T j (a + 1)) G k))))) (rng (n + 1)) := by
      rw [show n + 1 + m = (n + m) + 1 from Nat.succ_add n m]
      show sum (toSemi K) (fun j => K.mul (sg K j) (K.add (K.mul (LibEulerSum.dsum K B1 B2 (n + 1) 0 j)
          (LibDetPoly.Dn K (n + m) (minor (LibEulerSum.dsum K A1 A2 (n + 1)) j) (minor (LibEulerSum.dsum K B1 B2 (n + 1)) j) K.zero k))
          (K.mul (LibEulerSum.dsum K A1 A2 (n + 1) 0 j)
          (LibDetPoly.Dn K (n + m) (minor (LibEulerSum.dsum K A1 A2 (n + 1)) j) (minor (LibEulerSum.dsum K B1 B2 (n + 1)) j) K.zero (k + 1))))) (rng (n + m + 1)) = _
      rw [show n + m + 1 = (n + 1) + m from (Nat.succ_add n m).symm]
      rw [sum_trunc K (n + 1) _ (fun j hj => by
        obtain ⟨t, rfl⟩ := LibNatSub.le_ex hj
        rw [dsum_lohi K B1 B2 (n + 1) 0 t (Nat.succ_pos n), dsum_lohi K A1 A2 (n + 1) 0 t (Nat.succ_pos n)]
        generalize sg K (n + 1 + t) = x; generalize LibDetPoly.Dn K (n + m) _ _ K.zero k = y; generalize LibDetPoly.Dn K (n + m) _ _ K.zero (k + 1) = z; lib_ring) m]
      apply LibSum.sum_ext_mem (toSemi K); intro j hj
      have hj' : j < n + 1 := LibBinom.mem_rng hj
      have hm : ∀ kk, LibDetPoly.Dn K (n + m) (minor (LibEulerSum.dsum K A1 A2 (n + 1)) j) (minor (LibEulerSum.dsum K B1 B2 (n + 1)) j) K.zero kk
          = rconv K (T j) G kk := fun kk => by
        rw [← D_dsum m n kk (minor A1 j) A2 (minor B1 j) B2]
        exact LibCharCoef.D_ext K (n + m) kk _ _ _ _ K.zero (fun a b _ _ => minor_dsum K A1 A2 n j hj' a b) (fun a b _ _ => minor_dsum K B1 B2 n j hj' a b)
      rw [hm k, hm (k + 1), dsum_lo K B1 B2 (n + 1) 0 j (Nat.succ_pos n) hj', dsum_lo K A1 A2 (n + 1) 0 j (Nat.succ_pos n) hj']
      rfl
    rw [hL]
    -- unfold the right side
    show _ = K.add (K.mul (LibDetPoly.Dn K (n + 1) A1 B1 K.zero 0) (G (k + 1))) (rconv K (fun a => LibDetPoly.Dn K (n + 1) A1 B1 K.zero (a + 1)) G k)
    have h0 : LibDetPoly.Dn K (n + 1) A1 B1 K.zero 0 = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A1 0 j)) (T j 0)) (rng (n + 1)) := by
      show det K (n + 1) (LibDetPert.pl K A1 B1 K.zero) = _
      show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.add (A1 0 j) (K.mul K.zero (B1 0 j)))) (det K n (LibDetPert.pl K (minor A1 j) (minor B1 j) K.zero))) (rng (n + 1)) = _
      apply sum_ext (toSemi K); intro j
      rw [← LibDetPoly.D_zero K n (minor A1 j) (minor B1 j) K.zero]
      show _ = K.mul (K.mul (sg K j) (A1 0 j)) (LibDetPoly.D K 0 n (minor A1 j) (minor B1 j) K.zero)
      generalize LibDetPoly.D K 0 n (minor A1 j) (minor B1 j) K.zero = d; generalize sg K j = s; generalize A1 0 j = a; generalize B1 0 j = b; lib_ring
    have h1 : rconv K (fun a => LibDetPoly.Dn K (n + 1) A1 B1 K.zero (a + 1)) G k
        = sum (toSemi K) (fun j => K.add (K.mul (K.mul (sg K j) (B1 0 j)) (rconv K (T j) G k))
            (K.mul (K.mul (sg K j) (A1 0 j)) (rconv K (fun a => T j (a + 1)) G k))) (rng (n + 1)) := by
      show rconv K (fun a => sum (toSemi K) (fun j => K.mul (sg K j) (K.add (K.mul (B1 0 j) (T j a)) (K.mul (A1 0 j) (T j (a + 1))))) (rng (n + 1))) G k = _
      rw [rconv_sum K G k (fun j a => K.mul (sg K j) (K.add (K.mul (B1 0 j) (T j a)) (K.mul (A1 0 j) (T j (a + 1)))))]
      apply sum_ext (toSemi K); intro j
      rw [rconv_ext K G k _ (fun a => K.add (K.mul (K.mul (sg K j) (B1 0 j)) (T j a)) (K.mul (K.mul (sg K j) (A1 0 j)) (T j (a + 1))))
        (fun a => by generalize T j a = x; generalize T j (a + 1) = y; generalize sg K j = s; generalize A1 0 j = p; generalize B1 0 j = q; lib_ring),
        rconv_add, rconv_mul, rconv_mul K _ G k (fun a => T j (a + 1))]
    rw [h0, h1]
    have e1 : K.mul (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A1 0 j)) (T j 0)) (rng (n + 1))) (G (k + 1))
        = sum (toSemi K) (fun j => K.mul (K.mul (K.mul (sg K j) (A1 0 j)) (T j 0)) (G (k + 1))) (rng (n + 1)) :=
      LibSum.sum_mul (toSemi K) _ _ _
    rw [e1]
    refine Eq.trans ?_ (LibSum.sum_add (toSemi K) _ _ _)
    apply sum_ext (toSemi K); intro j
    generalize rconv K (T j) G k = x; generalize rconv K (fun a => T j (a + 1)) G k = y; generalize T j 0 = t0
    generalize G (k + 1) = g; generalize sg K j = s; generalize A1 0 j = p; generalize B1 0 j = q
    show K.mul s (K.add (K.mul q x) (K.mul p (K.add (K.mul t0 g) y))) = K.add (K.mul (K.mul (K.mul s p) t0) g) (K.add (K.mul (K.mul s q) x) (K.mul (K.mul s p) y))
    lib_ring

theorem rconv_sg : ∀ (k : Nat) (f g : Nat → R),
    rconv K (fun a => K.mul (sg K a) (f a)) (fun b => K.mul (sg K b) (g b)) k = K.mul (sg K k) (rconv K f g k)
  | 0, f, g => by show K.mul (K.mul K.one (f 0)) (K.mul K.one (g 0)) = K.mul K.one (K.mul (f 0) (g 0)); lib_ring
  | k + 1, f, g => by
    show K.add (K.mul (K.mul K.one (f 0)) (K.mul (sg K (k + 1)) (g (k + 1))))
        (rconv K (fun a => K.mul (sg K (a + 1)) (f (a + 1))) (fun b => K.mul (sg K b) (g b)) k)
      = K.mul (sg K (k + 1)) (K.add (K.mul (f 0) (g (k + 1))) (rconv K (fun a => f (a + 1)) g k))
    rw [rconv_ext K (fun b => K.mul (sg K b) (g b)) k (fun a => K.mul (sg K (a + 1)) (f (a + 1))) (fun a => K.mul (sg K a) (K.neg (f (a + 1)))) (fun a => by
      show K.mul (K.mul (sg K a) (K.neg K.one)) (f (a + 1)) = K.mul (sg K a) (K.neg (f (a + 1))); generalize sg K a = x; generalize f (a + 1) = y; lib_ring)]
    rw [rconv_sg k (fun a => K.neg (f (a + 1))) g]
    rw [rconv_ext K g k (fun a => K.neg (f (a + 1))) (fun a => K.mul (K.neg K.one) (f (a + 1))) (fun a => by generalize f (a + 1) = y; lib_ring), rconv_mul]
    rw [show sg K (k + 1) = K.mul (sg K k) (K.neg K.one) from rfl]
    generalize rconv K (fun a => f (a + 1)) g k = r; generalize sg K k = x; generalize f 0 = a; generalize g (k + 1) = b; lib_ring

theorem add_cancel_l : ∀ (n i j : Nat), n + i = n + j → i = j
  | 0, i, j, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, i, j, h => add_cancel_l n i j (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem id_dsum (n : Nat) (i j : Nat) : idM K i j = LibEulerSum.dsum K (idM K) (idM K) n i j := by
  cases Nat.lt_or_ge i n with
  | inl hi =>
    cases Nat.lt_or_ge j n with
    | inl hj => rw [dsum_lo K _ _ n i j hi hj]
    | inr hj =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hj
      rw [dsum_lohi K _ _ n i u hi]
      exact LibPrincMinor.idM_ne K (fun e => Nat.not_lt_of_le (Nat.le_add_right n u) (e ▸ hi))
  | inr hi =>
    obtain ⟨t, rfl⟩ := LibNatSub.le_ex hi
    cases Nat.lt_or_ge j n with
    | inl hj =>
      rw [dsum_hilo K _ _ n t j hj]
      exact LibPrincMinor.idM_ne K (fun e => Nat.not_lt_of_le (Nat.le_add_right n t) (e.symm ▸ hj))
    | inr hj =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hj
      rw [dsum_hi]
      cases Nat.decEq t u with
      | isTrue e => subst e; rw [LibPrincMinor.idM_eq, LibPrincMinor.idM_eq]
      | isFalse e => rw [LibPrincMinor.idM_ne K e, LibPrincMinor.idM_ne K (fun e' => e (add_cancel_l n t u e'))]

theorem neg_dsum (A B : Nat → Nat → R) (n i j : Nat) :
    LibCharCoef.neg K (LibEulerSum.dsum K A B n) i j = LibEulerSum.dsum K (LibCharCoef.neg K A) (LibCharCoef.neg K B) n i j := by
  cases Nat.lt_or_ge i n with
  | inl hi =>
    cases Nat.lt_or_ge j n with
    | inl hj => show K.neg (LibEulerSum.dsum K A B n i j) = _; rw [dsum_lo K _ _ n i j hi hj, dsum_lo K _ _ n i j hi hj]; rfl
    | inr hj =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hj
      show K.neg (LibEulerSum.dsum K A B n i (n + u)) = _; rw [dsum_lohi K _ _ n i u hi, dsum_lohi K _ _ n i u hi]; lib_ring
  | inr hi =>
    obtain ⟨t, rfl⟩ := LibNatSub.le_ex hi
    cases Nat.lt_or_ge j n with
    | inl hj =>
      show K.neg (LibEulerSum.dsum K A B n (n + t) j) = _; rw [dsum_hilo K _ _ n t j hj, dsum_hilo K _ _ n t j hj]; lib_ring
    | inr hj =>
      obtain ⟨u, rfl⟩ := LibNatSub.le_ex hj
      show K.neg (LibEulerSum.dsum K A B n (n + t) (n + u)) = _; rw [dsum_hi, dsum_hi]; rfl

/-- **Any A, B, k: c_k(A ⊕ B) = Σ_{a+b=k} c_a(A) c_b(B).** -/
theorem c_dsum_all (k n m : Nat) (A B : Nat → Nat → R) :
    LibCharPolyC.c K k (n + m) (LibEulerSum.dsum K A B n)
      = rconv K (fun a => LibCharPolyC.c K a n A) (fun b => LibCharPolyC.c K b m B) k := by
  show K.mul (sg K k) (LibDetPoly.Dn K (n + m) (idM K) (LibCharCoef.neg K (LibEulerSum.dsum K A B n)) K.zero k) = _
  rw [show LibDetPoly.Dn K (n + m) (idM K) (LibCharCoef.neg K (LibEulerSum.dsum K A B n)) K.zero k
      = LibDetPoly.Dn K (n + m) (LibEulerSum.dsum K (idM K) (idM K) n) (LibEulerSum.dsum K (LibCharCoef.neg K A) (LibCharCoef.neg K B) n) K.zero k from
    LibCharCoef.D_ext K (n + m) k _ _ _ _ K.zero (fun i j _ _ => id_dsum K n i j) (fun i j _ _ => neg_dsum K A B n i j)]
  rw [D_dsum, ← rconv_sg]
  rfl

end LibDsumDk

#print axioms LibDsumDk.minor_dsum

#print axioms LibDsumDk.D_dsum
#print axioms LibDsumDk.c_dsum_all

#print axioms LibDsumDk.sum_trunc
#print axioms LibDsumDk.rconv_sum
#print axioms LibDsumDk.rconv_sg
#print axioms LibDsumDk.add_cancel_l
#print axioms LibDsumDk.id_dsum
#print axioms LibDsumDk.neg_dsum
