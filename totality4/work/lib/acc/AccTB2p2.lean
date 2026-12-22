/-
  lib/acc/AccTB2p2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 214 (walls W34a/W34b for
  MOD_{2p^2} gates, p an odd prime, e.g. MOD_18, MOD_50): an AND of k functions of cube degree d (every modulus)
  that are ≡ 0 (mod 2p^2) at the empty input, while on every nonempty input of G some function is ≢ 0, forces
  |G| < need (k·d) (2k·(p−1)·p·d + 1) 0 = 2^{O(k p^2 d)} (tb_and2p2). Blocks come from
  lib/acc/AccTBMulti.stackK (parity of the k functions); on their unions "P ≡ 0 mod p^2" is two MOD_p conditions
  of degree ≤ p·d (lib/acc/AccCDDiv), bounded by lib/acc/AccTBModP.norp_multi.
    hpf, dblf, len_dblf, mem_dblf, dblf_mem, sq_odd, two_sq, tb_and2p2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCDDiv
import lib.acc.AccTB2p

namespace LibAccTB2p2
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccCubeProj LibAccCWSys
open LibAccTBStack LibAccTBMulti LibAccRamseyD LibAccDeg2Ramsey LibAccCDDiv LibAccTBModP LibAccTB2p

/-- the second MOD_p condition of "≡ 0 mod p^2", p = k + 1. -/
def hpf (k : Nat) (P : List Nat → Nat) : List Nat → Nat := fun Y => dv (k + 1) (P Y ^ (k + 1) + k * (k + 2) * P Y)

def dblf (h : (List Nat → Nat) → (List Nat → Nat)) : List (List Nat → Nat) → List (List Nat → Nat)
  | [] => []
  | P :: Ps => P :: h P :: dblf h Ps

theorem len_dblf (h : (List Nat → Nat) → (List Nat → Nat)) : ∀ Ps : List (List Nat → Nat),
    (dblf h Ps).length = 2 * Ps.length
  | [] => rfl
  | _ :: Ps => by
    show (dblf h Ps).length + 1 + 1 = 2 * (Ps.length + 1)
    rw [len_dblf h Ps]; generalize Ps.length = n; lib_nat

theorem mem_dblf (h : (List Nat → Nat) → (List Nat → Nat)) : ∀ (Ps : List (List Nat → Nat)) (Q : List Nat → Nat),
    Q ∈ dblf h Ps → ∃ P, P ∈ Ps ∧ (Q = P ∨ Q = h P)
  | [], _, hm => nomatch hm
  | P :: _, _, List.Mem.head _ => ⟨P, List.Mem.head _, Or.inl rfl⟩
  | P :: _, _, List.Mem.tail _ (List.Mem.head _) => ⟨P, List.Mem.head _, Or.inr rfl⟩
  | _ :: Ps, Q, List.Mem.tail _ (List.Mem.tail _ hm) =>
    match mem_dblf h Ps Q hm with
    | ⟨P', h1, h2⟩ => ⟨P', List.Mem.tail _ h1, h2⟩

theorem dblf_mem (h : (List Nat → Nat) → (List Nat → Nat)) : ∀ (Ps : List (List Nat → Nat)) (P : List Nat → Nat),
    P ∈ Ps → P ∈ dblf h Ps ∧ h P ∈ dblf h Ps
  | [], _, hm => nomatch hm
  | _ :: _, _, List.Mem.head _ => ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
  | _ :: Ps, P, List.Mem.tail _ hm =>
    match dblf_mem h Ps P hm with
    | ⟨a, b⟩ => ⟨List.Mem.tail _ (List.Mem.tail _ a), List.Mem.tail _ (List.Mem.tail _ b)⟩

theorem sq_odd (s : Nat) : (s + s + 1) * (s + s + 1) = (s * s + s * s + s + s) + (s * s + s * s + s + s) + 1 := by lib_nat

theorem two_sq (s c : Nat) (h2 : md 2 c = 0) (hq : md ((s + s + 1) * (s + s + 1)) c = 0) :
    md (2 * ((s + s + 1) * (s + s + 1))) c = 0 := by
  rw [sq_odd] at hq ⊢
  exact md_zero_of_dvd (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)) (two_q _ c h2 hq)

/-- **Tardos–Barrington bound for an AND of k MOD_{2p^2} conditions.** -/
theorem tb_and2p2 (s : Nat) (hs : 1 ≤ s + s) (hp : LibZp.Prime1 (s + s)) (Ps : List (List Nat → Nat)) (d : Nat)
    (G : List Nat) (hCD : ∀ P, P ∈ Ps → ∀ m, CD m G d P)
    (H0 : ∀ P, P ∈ Ps → md (2 * ((s + s + 1) * (s + s + 1))) (P []) = 0)
    (H1 : ∀ Y, Y ∈ pw G → Y ≠ [] → ∃ P, P ∈ Ps ∧ md (2 * ((s + s + 1) * (s + s + 1))) (P Y) ≠ 0) :
    G.length < need (Ps.length * d) (2 * Ps.length * ((s + s) * ((s + s + 1) * d)) + 1) 0 :=
  match Nat.lt_or_ge G.length (need (Ps.length * d) (2 * Ps.length * ((s + s) * ((s + s + 1) * d)) + 1) 0) with
  | Or.inl h => h
  | Or.inr hge => by
    have hp1 : 0 < s + s + 1 := Nat.succ_pos _
    have hpp : 0 < (s + s + 1) * (s + s + 1) := Nat.mul_pos hp1 hp1
    have hq : ∀ x, md (2 * ((s + s + 1) * (s + s + 1))) x = 0 → md ((s + s + 1) * (s + s + 1)) x = 0 := fun x hx => by
      rw [mdq_of _ x hpp, hx]; exact md_of_lt hpp hpp
    have h02 : ∀ P, P ∈ Ps → md 2 (P []) = 0 := fun P hP => by rw [md2_of, H0 P hP]; rfl
    obtain ⟨Bf, Pre, V, eG, hT, hne⟩ :=
      stackK Ps G d (fun P hP => hCD P hP 2) _ 0 (fun _ => []) [] G (inv0K Ps G h02) hge
    have hPG : SubL Pre G := by rw [eG]; exact subl_app V Pre Pre (subl_nil Pre)
    let N := up 0 (0 + (2 * Ps.length * ((s + s) * ((s + s + 1) * d)) + 1))
    have hN : SubL (un Bf N) G := subl_trans _ Pre G (hT N (subl_pw N N (subl_nil N))).1 hPG
    let Qs := (dblf (hpf (s + s)) Ps).map (fun P => fun S => P (un Bf S))
    have hproj : ∀ Q, Q ∈ Qs → CD (s + s + 1) N ((s + s + 1) * d) Q := by
      intro Q hQ
      obtain ⟨P', hP', e⟩ := mem_mapG _ _ Q hQ
      rw [e]
      obtain ⟨P, hP, e2⟩ := mem_dblf _ Ps P' hP'
      have hG : CD (s + s + 1) G ((s + s + 1) * d) P' := by
        match e2 with
        | Or.inl e2 =>
          rw [e2]
          have t := LibAccCDHalf.CD_up hp1 G d P (hCD P hP (s + s + 1)) ((s + s) * d)
          have ee : d + (s + s) * d = (s + s + 1) * d := by rw [Nat.succ_mul]; exact Nat.add_comm _ _
          exact ee ▸ t
        | Or.inr e2 => rw [e2]; exact CD_hp (s + s) hs hp G d P (hCD P hP _)
      exact CD_proj hp1 Bf N _ P' (CD_sub G (un Bf N) _ P' hN hG)
    have H0' : ∀ Q, Q ∈ Qs → md (s + s + 1) (Q []) = 0 := by
      intro Q hQ
      obtain ⟨P', hP', e⟩ := mem_mapG _ _ Q hQ
      rw [e]
      obtain ⟨P, hP, e2⟩ := mem_dblf _ Ps P' hP'
      show md (s + s + 1) (P' []) = 0
      have z := of_zp2 (s + s) hs (P []) (hq _ (H0 P hP))
      match e2 with
      | Or.inl e2 => rw [e2]; exact z.1
      | Or.inr e2 => rw [e2]; exact z.2
    have H1' : ∀ S, S ∈ pw N → S ≠ [] → ∃ Q, Q ∈ Qs ∧ md (s + s + 1) (Q S) ≠ 0 := by
      intro S hS hSne
      have t := hT S hS
      have hmem : un Bf S ∈ pw G := subl_pw G _ (subl_trans _ Pre G t.1 hPG)
      match S, hS, hSne with
      | [], _, hSne => exact absurd rfl hSne
      | j :: S', hS, _ =>
        have hj : j < 0 + (2 * Ps.length * ((s + s) * ((s + s + 1) * d)) + 1) := by
          have m := mem_up j _ 0 (mem_of_subl j (j :: S') N (pw_subl N _ hS) (List.Mem.head _))
          exact Nat.lt_of_lt_of_le m.2 (Nat.le_of_eq (Nat.zero_add _))
        obtain ⟨P, hP, hz⟩ := H1 _ hmem (LibAccTBMod6.un_ne Bf j S' (hne j hj))
        have hb := dblf_mem (hpf (s + s)) Ps P hP
        match e1 : md (s + s + 1) (P (un Bf (j :: S'))) with
        | r + 1 => exact ⟨fun S => P (un Bf S), mem_mapG' _ _ P hb.1, by rw [e1]; exact fun c => Nat.noConfusion c⟩
        | 0 =>
          match e3 : md (s + s + 1) (hpf (s + s) P (un Bf (j :: S'))) with
          | r + 1 => exact ⟨fun S => hpf (s + s) P (un Bf S), mem_mapG' _ _ (hpf (s + s) P) hb.2,
              by show md (s + s + 1) (hpf (s + s) P (un Bf (j :: S'))) ≠ 0; rw [e3]; exact fun c => Nat.noConfusion c⟩
          | 0 => exact absurd (two_sq s _ (t.2 P hP) (zp2_of (s + s) hs _ e1 e3)) hz
    have bound := norp_multi (s + s) hs hp Qs ((s + s + 1) * d) N hproj H0' H1'
    rw [len_up, Nat.zero_add, len_mapG, len_dblf] at bound
    exact absurd bound (Nat.not_succ_le_self _)

end LibAccTB2p2

#print axioms LibAccTB2p2.len_dblf
#print axioms LibAccTB2p2.mem_dblf
#print axioms LibAccTB2p2.dblf_mem
#print axioms LibAccTB2p2.sq_odd
#print axioms LibAccTB2p2.two_sq
#print axioms LibAccTB2p2.tb_and2p2
