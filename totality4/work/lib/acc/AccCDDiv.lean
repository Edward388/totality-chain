/-
  lib/acc/AccCDDiv.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 213 (moduli p^2 for the
  Tardos–Barrington bound): dividing by q lowers the modulus of cube degree. If f ≡ 0 (mod q) on all subsets of U
  and f has cube degree e modulo q·M, then Y ↦ f(Y)/q has cube degree e modulo M (CD_div; lib/acc/AccCDHalf is
  q = M = 2). For a prime p = k + 1 and h(x) = (x^p + k(k+2)·x)/p: x ≡ 0 (mod p^2) iff x ≡ 0 and h(x) ≡ 0
  (mod p) (zp2_of, of_zp2), and for P of cube degree d modulo p^2 the function h ∘ P has cube degree p·d modulo p
  (CD_hp). So "P ≡ 0 mod p^2" becomes two MOD_p conditions of degree ≤ p·d.
    dvq, mqM, dv_addq, CD_div, mulpow, fp0, zp2_of, of_zp2, CD_hp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCDHalf
import lib.acc.AccNorP

namespace LibAccCDDiv
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCDHalf LibAccNorP

theorem dvq (q M a : Nat) (hq : 0 < q) (hM : 0 < M) : md M (dv q a) = md M (dv q (md (q * M) a)) := by
  have e : a = q * (M * dv (q * M) a + dv q (md (q * M) a)) + md q (md (q * M) a) := by
    have s1 := spec (q * M) a
    have s2 := spec q (md (q * M) a)
    generalize dv q (md (q * M) a) = r1 at s2 ⊢
    generalize md q (md (q * M) a) = r0 at s2 ⊢
    generalize md (q * M) a = r at s1 s2 ⊢
    generalize dv (q * M) a = Q at s1 ⊢
    rw [s1, s2]; lib_nat
  have u := (md_unique (md_lt hq (md (q * M) a)) e).2
  rw [u, Nat.add_comm, md_add_mul hM]

theorem mqM (q M a : Nat) (hq : 0 < q) : md q a = md q (md (q * M) a) := by
  have e : q * M * dv (q * M) a + md (q * M) a = md (q * M) a + q * (M * dv (q * M) a) := by
    generalize dv (q * M) a = Q; generalize md (q * M) a = r; lib_nat
  exact (congrArg (md q) ((spec (q * M) a).trans e)).trans (md_add_mul hq _ _)

theorem dv_addq (q a b : Nat) (hq : 0 < q) (ha : md q a = 0) : dv q (a + b) = dv q a + dv q b := by
  have sa := spec q a
  have sb := spec q b
  rw [ha] at sa
  have e : a + b = q * (dv q a + dv q b) + md q b := by
    generalize dv q a = p at sa ⊢
    generalize dv q b = r at sb ⊢
    generalize md q b = t at sb ⊢
    rw [sa, sb]; lib_nat
  exact (md_unique (md_lt hq b) e).2

/-- **Division by q: cube degree modulo q·M of a multiple of q gives cube degree modulo M of the quotient.** -/
theorem CD_div (q M : Nat) (hq : 0 < q) (hM : 0 < M) : ∀ (U : List Nat) (e : Nat) (f : List Nat → Nat),
    (∀ Y, Y ∈ pw U → md q (f Y) = 0) → CD (q * M) U e f → CD M U e (fun Y => dv q (f Y))
  | [], _, _, _, _ => trivial
  | x :: U, 0, f, hev, ⟨h1, h2⟩ =>
    ⟨CD_div q M hq hM U 0 f (fun Y hY => hev Y (pw_l hY)) h1, fun Y hY => by
      show md M (dv q (f (x :: Y))) = md M (dv q (f Y))
      rw [dvq q M (f (x :: Y)) hq hM, h2 Y hY, ← dvq q M _ hq hM]⟩
  | x :: U, d + 1, f, hev, ⟨h1, g, hg, h2⟩ => by
    have hgev : ∀ Y, Y ∈ pw U → md q (g Y) = 0 := by
      intro Y hY
      have a1 : md q (f Y + g Y) = 0 := by
        rw [mqM q M _ hq, ← h2 Y hY, ← mqM q M _ hq]; exact hev _ (pw_r hY)
      rw [md_add hq, hev Y (pw_l hY), Nat.zero_add, md_md hq] at a1
      exact a1
    refine ⟨CD_div q M hq hM U (d + 1) f (fun Y hY => hev Y (pw_l hY)) h1, fun Y => dv q (g Y),
      CD_div q M hq hM U d g hgev hg, ?_⟩
    intro Y hY
    show md M (dv q (f (x :: Y))) = md M (dv q (f Y) + dv q (g Y))
    rw [dvq q M (f (x :: Y)) hq hM, h2 Y hY, ← dvq q M _ hq hM, dv_addq q _ _ hq (hev Y (pw_l hY))]

theorem mulpow (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [mulpow a b n]; generalize a ^ n = u; generalize b ^ n = v; lib_nat

/-- x^p + k(k+2)·x ≡ 0 (mod p) for p = k + 1 prime. -/
theorem fp0 (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (x : Nat) : md (k + 1) (x ^ (k + 1) + k * (k + 2) * x) = 0 := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  match e : md (k + 1) x with
  | 0 =>
    have h1 : md (k + 1) (x ^ (k + 1)) = 0 := pow_zero_md hm x e k
    have h2 : md (k + 1) (k * (k + 2) * x) = 0 := by rw [← md_mul_r hm, e, Nat.mul_zero]; exact md_of_lt hm hm
    rw [md_add hm, h1, h2]; exact md_of_lt hm hm
  | r + 1 =>
    have hne : md (k + 1) x ≠ 0 := by rw [e]; exact fun c => Nat.noConfusion c
    have hf := LibASigPrimeExp.fermat_md hk hp hne
    have h1 : md (k + 1) (x ^ (k + 1)) = md (k + 1) x := by
      show md (k + 1) (x ^ k * x) = md (k + 1) x
      rw [md_mul hm, hf, Nat.one_mul, md_md hm]
    rw [md_add hm, h1, ← md_add hm]
    have ee : x + k * (k + 2) * x = (k + 1) * ((k + 1) * x) + 0 := by generalize x = y; generalize k = j; lib_nat
    exact (md_unique hm ee).1

theorem zp2_of (k : Nat) (hk : 1 ≤ k) (x : Nat) (hx : md (k + 1) x = 0)
    (hh : md (k + 1) (dv (k + 1) (x ^ (k + 1) + k * (k + 2) * x)) = 0) : md ((k + 1) * (k + 1)) x = 0 := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  have sx := spec (k + 1) x
  rw [hx] at sx
  generalize dv (k + 1) x = y at sx
  subst sx
  match k, hk with
  | j + 1, _ =>
    have e : ((j + 1 + 1) * y + 0) ^ (j + 1 + 1) + (j + 1) * (j + 1 + 2) * ((j + 1 + 1) * y + 0) =
        (j + 1 + 1) * ((j + 1 + 1) * ((j + 1 + 1) ^ j * y ^ (j + 2)) + (j + 1) * (j + 1 + 2) * y) + 0 := by
      rw [Nat.add_zero, mulpow]
      show (j + 1 + 1) ^ j * (j + 1 + 1) * (j + 1 + 1) * y ^ (j + 2) + (j + 1) * (j + 1 + 2) * ((j + 1 + 1) * y) =
        (j + 1 + 1) * ((j + 1 + 1) * ((j + 1 + 1) ^ j * y ^ (j + 2)) + (j + 1) * (j + 1 + 2) * y) + 0
      generalize (j + 1 + 1) ^ j = A; generalize y ^ (j + 2) = B; generalize j = i; lib_nat
    rw [e, (md_unique hm rfl).2] at hh
    have sw : md (j + 1 + 1) ((j + 1) * (j + 1 + 2) * y) = md (j + 1 + 1) ((j + 1 + 1) * ((j + 1 + 1) ^ j * y ^ (j + 2)) + (j + 1) * (j + 1 + 2) * y) := by
      rw [Nat.add_comm ((j + 1 + 1) * ((j + 1 + 1) ^ j * y ^ (j + 2))) ((j + 1) * (j + 1 + 2) * y), md_add_mul hm]
    rw [← sw] at hh
    -- hh : md p (k(k+2) y) = 0, so y ≡ 0
    have hy : md (j + 1 + 1) y = 0 := by
      have e2 : y + (j + 1) * (j + 1 + 2) * y = (j + 1 + 1) * ((j + 1 + 1) * y) + 0 := by generalize y = u; generalize j = i; lib_nat
      have t := (md_unique hm e2).1
      rw [md_add hm, hh, Nat.add_zero] at t
      exact (md_md hm y).symm.trans t
    have sy := spec (j + 1 + 1) y
    rw [hy] at sy
    generalize dv (j + 1 + 1) y = z at sy
    subst sy
    exact (md_unique (Nat.mul_pos hm hm) (show (j + 1 + 1) * ((j + 1 + 1) * z + 0) + 0 = (j + 1 + 1) * (j + 1 + 1) * z + 0 by
      generalize j + 1 + 1 = p; lib_nat)).1

theorem of_zp2 (k : Nat) (hk : 1 ≤ k) (x : Nat) (h : md ((k + 1) * (k + 1)) x = 0) :
    md (k + 1) x = 0 ∧ md (k + 1) (dv (k + 1) (x ^ (k + 1) + k * (k + 2) * x)) = 0 := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  have sx := spec ((k + 1) * (k + 1)) x
  rw [h] at sx
  generalize dv ((k + 1) * (k + 1)) x = z at sx
  subst sx
  refine ⟨(md_unique hm (show (k + 1) * (k + 1) * z + 0 = (k + 1) * ((k + 1) * z) + 0 by generalize k + 1 = p; lib_nat)).1, ?_⟩
  match k, hk with
  | j + 1, _ =>
    have e : ((j + 1 + 1) * (j + 1 + 1) * z + 0) ^ (j + 1 + 1) + (j + 1) * (j + 1 + 2) * ((j + 1 + 1) * (j + 1 + 1) * z + 0) =
        (j + 1 + 1) * ((j + 1 + 1) * (((j + 1 + 1) * (j + 1 + 1) * z) ^ j * (j + 1 + 1) * (j + 1 + 1) * z * z
          + (j + 1) * (j + 1 + 2) * z)) + 0 := by
      rw [Nat.add_zero, Nat.add_zero]
      show ((j + 1 + 1) * (j + 1 + 1) * z) ^ j * ((j + 1 + 1) * (j + 1 + 1) * z) * ((j + 1 + 1) * (j + 1 + 1) * z) +
          (j + 1) * (j + 1 + 2) * ((j + 1 + 1) * (j + 1 + 1) * z) = _
      generalize ((j + 1 + 1) * (j + 1 + 1) * z) ^ j = C
      generalize j = i; lib_nat
    rw [e, (md_unique hm rfl).2]
    exact (md_unique hm (Nat.add_zero _).symm).1

/-- **The second MOD_p condition of "≡ 0 mod p^2" has cube degree p·d modulo p.** -/
theorem CD_hp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (U : List Nat) (d : Nat) (P : List Nat → Nat)
    (hP : CD ((k + 1) * (k + 1)) U d P) :
    CD (k + 1) U ((k + 1) * d) (fun Y => dv (k + 1) (P Y ^ (k + 1) + k * (k + 2) * P Y)) := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  have hmm : 0 < (k + 1) * (k + 1) := Nat.mul_pos hm hm
  have hup : CD ((k + 1) * (k + 1)) U ((k + 1) * d) P := by
    have t := LibAccCDHalf.CD_up hmm U d P hP (k * d)
    have e : d + k * d = (k + 1) * d := by rw [Nat.succ_mul]; exact Nat.add_comm _ _
    exact e ▸ t
  have t : CD ((k + 1) * (k + 1)) U ((k + 1) * d) (fun Y => P Y ^ (k + 1) + k * (k + 2) * P Y) :=
    CD_add hmm U _ _ _ (CD_pow hmm U d P hP (k + 1)) (CD_smul hmm (k * (k + 2)) U _ P hup)
  exact CD_div (k + 1) (k + 1) hm hm U _ _ (fun Y _ => fp0 k hk hp (P Y)) t

end LibAccCDDiv

#print axioms LibAccCDDiv.dvq
#print axioms LibAccCDDiv.mqM
#print axioms LibAccCDDiv.dv_addq
#print axioms LibAccCDDiv.CD_div
#print axioms LibAccCDDiv.mulpow
#print axioms LibAccCDDiv.fp0
#print axioms LibAccCDDiv.zp2_of
#print axioms LibAccCDDiv.of_zp2
#print axioms LibAccCDDiv.CD_hp
