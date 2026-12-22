/-
  lib/acc/AccTBModP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 208 (walls W34a/W34b for
  the moduli 2p, p prime): an AND of k functions of cube degree d (mod 2 and mod p) that vanish at the empty input
  modulo 2 and modulo p, while on every nonempty input of G some function is nonzero modulo 2 or modulo p, forces
  |G| < need (k·d) (k·(p−1)·d + 1) 0. Blocks even for all functions come from lib/acc/AccTBMulti.stackK; on their
  unions the product Π (1 + (p−1)·P^(p−1)) ≡ [all P ≡ 0] (mod p) (Fermat) has cube degree k(p−1)d (norp_multi).
  For p = 3 this is lib/acc/AccTBMulti.tb_and.
    prodP, CD_prodP, fac_zero, fac_ne, prodP_one, prodP_zero, norp_multi, tb_andP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBFail
import lib.acc.AccNorP

namespace LibAccTBModP
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccNor3 LibAccNorP LibAccRamseyD LibAccDeg2Ramsey

/-- Π_{P} (1 + k·P Y ^ k). -/
def prodP (k : Nat) : List (List Nat → Nat) → List Nat → Nat
  | [], _ => 1
  | P :: Ps, Y => (1 + k * P Y ^ k) * prodP k Ps Y

theorem CD_prodP (k : Nat) (U : List Nat) (d : Nat) : ∀ Ps : List (List Nat → Nat), (∀ P, P ∈ Ps → CD (k + 1) U d P) →
    CD (k + 1) U (Ps.length * (k * d)) (prodP k Ps)
  | [], _ => CD_const (k + 1) 1 U _
  | P :: Ps, H => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    have hP := H P (List.Mem.head _)
    have t := CD_mul hm U (k * d) (Ps.length * (k * d)) (fun Y => 1 + k * P Y ^ k) (prodP k Ps)
      (CD_add hm U (k * d) _ _ (CD_const (k + 1) 1 U _) (CD_smul hm k U (k * d) _ (CD_pow hm U d P hP k)))
      (CD_prodP k U d Ps (fun P' hP' => H P' (List.Mem.tail _ hP')))
    have e : k * d + Ps.length * (k * d) = (Ps.length + 1) * (k * d) := by
      rw [Nat.succ_mul]; exact Nat.add_comm _ _
    exact e ▸ t

theorem fac_zero (k : Nat) (hk : 1 ≤ k) (x : Nat) (hx : md (k + 1) x = 0) : md (k + 1) (1 + k * x ^ k) = md (k + 1) 1 := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  have hz : md (k + 1) (x ^ k) = 0 := by
    match k, hk with
    | j + 1, _ => exact pow_zero_md (Nat.succ_pos (j + 1)) x hx j
  have t : md (k + 1) (k * x ^ k) = 0 := by rw [← md_mul_r hm, hz, Nat.mul_zero]; exact md_of_lt hm hm
  rw [md_add hm, t, md_add_l hm]

theorem fac_ne (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (x : Nat) (hx : md (k + 1) x ≠ 0) :
    md (k + 1) (1 + k * x ^ k) = 0 := by
  have hm : 0 < k + 1 := Nat.succ_pos k
  have t : md (k + 1) (k * x ^ k) = md (k + 1) k := by
    rw [← md_mul_r hm, LibASigPrimeExp.fermat_md hk hp hx, Nat.mul_one]
  rw [md_add hm, t, ← md_add hm, (md_unique hm (show 1 + k = (k + 1) * 1 + 0 by lib_nat)).1]

theorem prodP_one (k : Nat) (hk : 1 ≤ k) (Y : List Nat) : ∀ Ps : List (List Nat → Nat),
    (∀ P, P ∈ Ps → md (k + 1) (P Y) = 0) → md (k + 1) (prodP k Ps Y) = md (k + 1) 1
  | [], _ => rfl
  | P :: Ps, H => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    show md (k + 1) ((1 + k * P Y ^ k) * prodP k Ps Y) = md (k + 1) 1
    rw [md_mul hm, fac_zero k hk (P Y) (H P (List.Mem.head _)),
      prodP_one k hk Y Ps (fun P' hP' => H P' (List.Mem.tail _ hP')), ← md_mul hm, Nat.mul_one]

theorem prodP_zero (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (Y : List Nat) :
    ∀ (Ps : List (List Nat → Nat)) (P : List Nat → Nat), P ∈ Ps → md (k + 1) (P Y) ≠ 0 → md (k + 1) (prodP k Ps Y) = 0
  | [], _, hP, _ => nomatch hP
  | Q :: Ps, P, hP, hne => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    show md (k + 1) ((1 + k * Q Y ^ k) * prodP k Ps Y) = 0
    rw [md_mul hm]
    match hP with
    | List.Mem.head _ => rw [fac_ne k hk hp (P Y) hne, Nat.zero_mul]; exact md_of_lt hm hm
    | List.Mem.tail _ hP' => rw [prodP_zero k hk hp Y Ps P hP' hne, Nat.mul_zero]; exact md_of_lt hm hm

/-- **MOD_p bound for k functions of cube degree d.** -/
theorem norp_multi (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (Ps : List (List Nat → Nat)) (d : Nat) (U : List Nat)
    (hP : ∀ P, P ∈ Ps → CD (k + 1) U d P) (H0 : ∀ P, P ∈ Ps → md (k + 1) (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw U → Y ≠ [] → ∃ P, P ∈ Ps ∧ md (k + 1) (P Y) ≠ 0) :
    U.length ≤ Ps.length * (k * d) :=
  match Nat.lt_or_ge (Ps.length * (k * d)) U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    have hind : ∀ Y, Y ∈ pw U → md (k + 1) (prodP k Ps Y) = md (k + 1) (ind Y) := by
      intro Y hY
      match Y, hY with
      | [], _ => rw [prodP_one k hk [] Ps H0]; rfl
      | y :: Y', hY =>
        obtain ⟨P, hPm, hne⟩ := H1 (y :: Y') hY (fun e => nomatch e)
        rw [prodP_zero k hk hp (y :: Y') Ps P hPm hne]; exact (md_of_lt hm hm).symm
    have alt := cd_alt hm U _ (prodP k Ps) (CD_prodP k U d Ps hP) hlt
    rw [mdsum hm (prodP k Ps) ind _ (fun T hT => hind T ((pw2_sub U T).1 hT)),
      mdsum hm (prodP k Ps) ind _ (fun T hT => hind T ((pw2_sub U T).2 hT)), (ind_sums U).1, (ind_sums U).2,
      md_of_lt hm (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hk)), md_of_lt hm hm] at alt
    exact Nat.noConfusion alt

/-- **Tardos–Barrington bound for k functions modulo 2p.** -/
theorem tb_andP (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (Ps : List (List Nat → Nat)) (d : Nat) (G : List Nat)
    (hCD : ∀ P, P ∈ Ps → ∀ m, CD m G d P)
    (H0 : ∀ P, P ∈ Ps → md 2 (P []) = 0 ∧ md (k + 1) (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ (md 2 (P Y) ≠ 0 ∨ md (k + 1) (P Y) ≠ 0)) :
    G.length < need (Ps.length * d) (Ps.length * (k * d) + 1) 0 :=
  match Nat.lt_or_ge G.length (need (Ps.length * d) (Ps.length * (k * d) + 1) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
      stackK Ps G d (fun P hP => hCD P hP 2) _ 0 (fun _ => []) [] G (inv0K Ps G (fun P hP => (H0 P hP).1)) hge
    have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
    let N := up 0 (0 + (Ps.length * (k * d) + 1))
    have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
    have hproj : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → CD (k + 1) N d Q := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact CD_proj (Nat.succ_pos k) Bf N d P (CD_sub G (un Bf N) d P hN (hCD P hP (k + 1)))
    have H0' : ∀ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) → md (k + 1) (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P, hP, e⟩ := mem_mapG _ Ps Q hQ
      rw [e]; exact (H0 P hP).2
    have H1' : ∀ S, S ∈ pw N → S ≠ [] → ∃ Q, Q ∈ Ps.map (fun P => fun S => P (un Bf S)) ∧ md (k + 1) (Q S) ≠ 0 := by
      intro S hS hSne
      have t := hT S hS
      have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
      match S, hS, hSne with
      | [], _, hSne => exact absurd rfl hSne
      | j :: S', hS, _ =>
        have hj : j < 0 + (Ps.length * (k * d) + 1) := by
          have m := mem_up j _ 0 (mem_of_subl j (j :: S') N (pw_subl N _ hS) (List.Mem.head _))
          exact Nat.lt_of_lt_of_le m.2 (Nat.le_of_eq (Nat.zero_add _))
        obtain ⟨P, hP, h6⟩ := H1 _ hmem (LibAccTBMod6.un_ne Bf j S' (hne j hj))
        match h6 with
        | Or.inl h2 => exact absurd (t.2 P hP) h2
        | Or.inr hp' => exact ⟨fun S => P (un Bf S), mem_mapG' _ Ps P hP, hp'⟩
    have bound := norp_multi k hk hp _ d N hproj H0' H1'
    rw [len_up, Nat.zero_add, len_mapG] at bound
    exact absurd bound (Nat.not_succ_le_self _)

end LibAccTBModP

#print axioms LibAccTBModP.CD_prodP
#print axioms LibAccTBModP.fac_zero
#print axioms LibAccTBModP.fac_ne
#print axioms LibAccTBModP.prodP_one
#print axioms LibAccTBModP.prodP_zero
#print axioms LibAccTBModP.norp_multi
#print axioms LibAccTBModP.tb_andP
