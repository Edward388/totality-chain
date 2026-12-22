/-
  lib/acc/AccTBStages.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 217 (walls W34a/W34b
  for every squarefree-type modulus with any number of prime factors): a list of stacking stages (m_i, c_i), each
  with a Chevalley–Warning step CZ m_i d c_i (lib/acc/AccStackG: m = 2 with c = d, or a prime p with c = (p−1)d),
  and a last prime q. If k functions of cube degree d vanish at the empty input modulo every m_i and q, while on
  every nonempty input of G some function is nonzero modulo some m_i or q, then |G| < bnd k q d stages, where
  bnd [] = k(q−1)d + 1 and bnd ((m, c) :: st) = need (kc) (bnd st) 0 (tb_stages). The proof is one induction on
  the stage list: stack blocks for the first stage, project to the ground set of blocks (lib/acc/AccCubeProj),
  and apply the induction hypothesis there; the base case is lib/acc/AccTBModP.norp_multi. lib/acc/AccTB2pq is
  the case of two stages.
    bnd, tb_stages
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB2pq

namespace LibAccTBStages
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccRamseyD LibAccDeg2Ramsey LibAccTBModP LibAccStackG LibAccTB2pq

/-- the size bound for k functions, last prime q = kq + 1, degree d. -/
def bnd (k kq d : Nat) : List (Nat × Nat) → Nat
  | [] => k * (kq * d) + 1
  | s :: st => need (k * s.2) (bnd k kq d st) 0

/-- **Tardos–Barrington bound through any list of stacking stages.** -/
theorem tb_stages (kq : Nat) (hkq : 1 ≤ kq) (hpq : LibZp.Prime1 kq) (d : Nat) :
    ∀ (stages : List (Nat × Nat)), (∀ s, s ∈ stages → 0 < s.1 ∧ CZ s.1 d s.2) →
    ∀ (Ps : List (List Nat → Nat)) (G : List Nat), (∀ P, P ∈ Ps → ∀ m, 0 < m → CD m G d P) →
    (∀ P, P ∈ Ps → (∀ s, s ∈ stages → md s.1 (P []) = 0) ∧ md (kq + 1) (P []) = 0) →
    (∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ ((∃ s, s ∈ stages ∧ md s.1 (P Y) ≠ 0) ∨ md (kq + 1) (P Y) ≠ 0)) →
    G.length < bnd Ps.length kq d stages
  | [], _, Ps, G, hCD, H0, H1 => by
    have H1' : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ md (kq + 1) (P Y) ≠ 0 := by
      intro Y hY hne
      obtain ⟨P, hP, h⟩ := H1 Y hY hne
      match h with
      | Or.inl ⟨_, hs, _⟩ => exact nomatch hs
      | Or.inr h => exact ⟨P, hP, h⟩
    exact Nat.lt_succ_of_le (norp_multi kq hkq hpq Ps d G (fun P hP => hCD P hP _ (Nat.succ_pos kq))
      (fun P hP => (H0 P hP).2) H1')
  | s :: st, hZ, Ps, G, hCD, H0, H1 =>
    match Nat.lt_or_ge G.length (need (Ps.length * s.2) (bnd Ps.length kq d st) 0) with
    | Or.inl h => h
    | Or.inr hge => by
      have hs := hZ s (List.Mem.head _)
      obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
        stackG s.1 d s.2 hs.1 hs.2 Ps G (fun P hP => hCD P hP _ hs.1) _ 0 (fun _ => []) [] G
          (inv0G s.1 Ps G (fun P hP => (H0 P hP).1 s (List.Mem.head _))) hge
      have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
      let N := up 0 (0 + bnd Ps.length kq d st)
      have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
      let Ps1 := Ps.map (fun P => fun S => P (un Bf S))
      have hCD1 : ∀ Q, Q ∈ Ps1 → ∀ m, 0 < m → CD m N d Q := by
        intro Q hQ m hm
        obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
        rw [e]; exact CD_proj hm Bf N d P (CD_sub G (un Bf N) d P hN (hCD P hP m hm))
      have H0' : ∀ Q, Q ∈ Ps1 → (∀ s', s' ∈ st → md s'.1 (Q []) = 0) ∧ md (kq + 1) (Q []) = 0 := by
        intro Q hQ
        obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
        rw [e]
        exact ⟨fun s' hs' => (H0 P hP).1 s' (List.Mem.tail _ hs'), (H0 P hP).2⟩
      have H1' : ∀ S, S ∈ pw N → S ≠ [] →
          ∃ Q, Q ∈ Ps1 ∧ ((∃ s', s' ∈ st ∧ md s'.1 (Q S) ≠ 0) ∨ md (kq + 1) (Q S) ≠ 0) := by
        intro S hS hSne
        have t := hT S hS
        have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
        have ne : un Bf S ≠ [] := un_cons_ne Bf _ hne S hSne (un_sub _ S (pw_subl N S hS))
        obtain ⟨P, hP, h⟩ := H1 _ hmem ne
        refine ⟨fun S => P (un Bf S), mem_mapG' _ Ps P hP, ?_⟩
        match h with
        | Or.inr h => exact Or.inr h
        | Or.inl ⟨s', hs', h'⟩ =>
          match s', hs', h' with
          | _, List.Mem.head _, h' => exact absurd (t.2 P hP) h'
          | s', List.Mem.tail _ hs'', h' => exact Or.inl ⟨s', hs'', h'⟩
      have ih := tb_stages kq hkq hpq d st (fun s' hs' => hZ s' (List.Mem.tail _ hs')) Ps1 N hCD1 H0' H1'
      rw [len_up, Nat.zero_add, len_mapG] at ih
      exact absurd ih (Nat.lt_irrefl _)

end LibAccTBStages

#print axioms LibAccTBStages.tb_stages
