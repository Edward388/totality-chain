/-
  lib/acc/AccTB2pq.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 216 (walls W34a/W34b for
  moduli with three prime factors, e.g. MOD_30): an AND of k functions of cube degree d (every modulus) that vanish
  at the empty input modulo 2, p and q (p, q primes), while on every nonempty input of G some function is nonzero
  modulo 2, p or q, forces |G| < need (kd) (need (k(p−1)d) (k(q−1)d + 1) 0) 0 (tb_and2pq). Two stacking stages
  (lib/acc/AccStackG): blocks even for all functions, then — on the projected ground set of blocks — blocks of
  blocks ≡ 0 mod p (czp); the last MOD_q bound is lib/acc/AccTBModP.norp_multi. The bound is doubly exponential in
  kqd (one level per extra prime factor).
    un_sub, un_cons_ne, tb_and2pq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccStackG

namespace LibAccTB2pq
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccRamseyD LibAccDeg2Ramsey LibAccTBModP LibAccStackG LibAccRamseyEH LibAccDegDFail

theorem un_sub (K : Nat) (S : List Nat) (h : SubL S (up 0 K)) : ∀ j, j ∈ S → j < K :=
  fun j hj => Nat.lt_of_lt_of_le (mem_up j _ 0 (mem_of_subl j S _ h hj)).2 (Nat.le_of_eq (Nat.zero_add K))

theorem un_cons_ne (Bf : Nat → List Nat) (K : Nat) (hne : ∀ j, j < K → Bf j ≠ []) :
    ∀ S, S ≠ [] → (∀ j, j ∈ S → j < K) → un Bf S ≠ []
  | [], h, _ => absurd rfl h
  | j :: S', _, hl => LibAccTBMod6.un_ne Bf j S' (hne j (hl j (List.Mem.head _)))

/-- **Tardos–Barrington bound for an AND of k MOD_{2pq} conditions.** -/
theorem tb_and2pq (kp kq : Nat) (hkp : 1 ≤ kp) (hpp : LibZp.Prime1 kp) (hkq : 1 ≤ kq) (hpq : LibZp.Prime1 kq)
    (Ps : List (List Nat → Nat)) (d : Nat) (G : List Nat) (hCD : ∀ P, P ∈ Ps → ∀ m, CD m G d P)
    (H0 : ∀ P, P ∈ Ps → md 2 (P []) = 0 ∧ md (kp + 1) (P []) = 0 ∧ md (kq + 1) (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ (md 2 (P Y) ≠ 0 ∨ md (kp + 1) (P Y) ≠ 0 ∨ md (kq + 1) (P Y) ≠ 0)) :
    G.length < need (Ps.length * d) (need (Ps.length * (kp * d)) (Ps.length * (kq * d) + 1) 0) 0 :=
  match Nat.lt_or_ge G.length (need (Ps.length * d) (need (Ps.length * (kp * d)) (Ps.length * (kq * d) + 1) 0) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    have h2 : 0 < 2 := by decide
    have hp1 : 0 < kp + 1 := Nat.succ_pos kp
    have hq1 : 0 < kq + 1 := Nat.succ_pos kq
    -- stage 1: blocks even for all functions
    obtain ⟨Bf1, Pre1, V1, eG1, hT1, hne1⟩ :=
      stackG 2 d d h2 (cz2 d) Ps G (fun P hP => hCD P hP 2) _ 0 (fun _ => []) [] G
        (inv0G 2 Ps G (fun P hP => (H0 P hP).1)) hge
    have hPG : SubL Pre1 G := by rw [eG1]; exact subl_app V1 Pre1 Pre1 (subl_nil Pre1)
    let K1 := need (Ps.length * (kp * d)) (Ps.length * (kq * d) + 1) 0
    let N1 := up 0 (0 + K1)
    have hN1 : SubL (un Bf1 N1) G := subl_trans _ Pre1 G (hT1 N1 (subl_pw N1 N1 (subl_nil N1))).1 hPG
    let Ps1 := Ps.map (fun P => fun S => P (un Bf1 S))
    have hCD1 : ∀ Q, Q ∈ Ps1 → ∀ m, 0 < m → CD m N1 d Q := by
      intro Q hQ m hm
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact CD_proj hm Bf1 N1 d P (CD_sub G (un Bf1 N1) d P hN1 (hCD P hP m))
    have hge2 : need (Ps1.length * (kp * d)) (Ps.length * (kq * d) + 1) 0 ≤ N1.length := by
      rw [len_mapG, len_up, Nat.zero_add]; exact Nat.le_refl _
    -- stage 2: blocks of blocks vanish modulo p
    obtain ⟨Bf2, Pre2, V2, eG2, hT2, hne2⟩ :=
      stackG (kp + 1) d (kp * d) hp1 (czp kp hkp hpp d) Ps1 N1 (fun Q hQ => hCD1 Q hQ _ hp1) _ 0 (fun _ => []) [] N1
        (inv0G (kp + 1) Ps1 N1 (fun Q hQ => by
          obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
          rw [e]; exact (H0 P hP).2.1)) hge2
    have hPN : SubL Pre2 N1 := by rw [eG2]; exact subl_app V2 Pre2 Pre2 (subl_nil Pre2)
    let N2 := up 0 (0 + (Ps.length * (kq * d) + 1))
    have hN2 : SubL (un Bf2 N2) N1 := subl_trans _ Pre2 N1 (hT2 N2 (subl_pw N2 N2 (subl_nil N2))).1 hPN
    let Qs := Ps.map (fun P => fun S => P (un Bf1 (un Bf2 S)))
    have hproj : ∀ Q, Q ∈ Qs → CD (kq + 1) N2 d Q := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]
      have t := hCD1 (fun S => P (un Bf1 S)) (mem_mapG' _ Ps P hP) (kq + 1) hq1
      exact CD_proj hq1 Bf2 N2 d (fun S => P (un Bf1 S)) (CD_sub N1 (un Bf2 N2) d _ hN2 t)
    have H0' : ∀ Q, Q ∈ Qs → md (kq + 1) (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact (H0 P hP).2.2
    have H1' : ∀ S, S ∈ pw N2 → S ≠ [] → ∃ Q, Q ∈ Qs ∧ md (kq + 1) (Q S) ≠ 0 := by
      intro S hS hSne
      have t2 := hT2 S hS
      have hS1 : SubL (un Bf2 S) N1 := subl_trans _ Pre2 N1 t2.1 hPN
      have t1 := hT1 (un Bf2 S) (subl_pw N1 _ hS1)
      have hmem : un Bf1 (un Bf2 S) ∈ pw G := subl_pw G _ (subl_trans _ Pre1 G t1.1 hPG)
      have ne2 : un Bf2 S ≠ [] := un_cons_ne Bf2 _ hne2 S hSne (un_sub _ S (pw_subl N2 S hS))
      have ne1 : un Bf1 (un Bf2 S) ≠ [] := un_cons_ne Bf1 _ hne1 _ ne2 (un_sub _ _ hS1)
      obtain ⟨P, hP, hz⟩ := H1 _ hmem ne1
      match hz with
      | Or.inl h => exact absurd (t1.2 P hP) h
      | Or.inr (Or.inl h) => exact absurd (t2.2 (fun S => P (un Bf1 S)) (mem_mapG' _ Ps P hP)) h
      | Or.inr (Or.inr h) => exact ⟨_, mem_mapG' _ Ps P hP, h⟩
    have bound := norp_multi kq hkq hpq Qs d N2 hproj H0' H1'
    rw [len_up, Nat.zero_add, len_mapG] at bound
    exact absurd bound (Nat.not_succ_le_self _)

end LibAccTB2pq

#print axioms LibAccTB2pq.un_sub
#print axioms LibAccTB2pq.un_cons_ne
#print axioms LibAccTB2pq.tb_and2pq
