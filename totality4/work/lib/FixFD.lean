/-
  lib/FixFD.lean — T46 shared library (G1616, G1617): the Frobenius-fixed subfield as finite-field data, and finite
  fields of every size p^n.

    attachL        a list of elements satisfying P as a list of the subtype (len_attach, mem_attach, dist_attach)
    fixDec         decidable equality on the subtype
    fix_fd         FFData G of size p^D, n ∣ D, n ≥ 1  ⇒  FFData on {x // x^(p^n) = x} of size exactly p^n
    exact_ff       p = 2m + 3 prime, n ≥ 1  ⇒  ∃ finite-field data of characteristic p and size exactly p^n
    exact_ff2      the same for p = 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixSub
import lib.FixCount
import lib.F2Data

namespace LibFixFD
open DetChain LibRing LibDist LibKumUnits LibKumTower LibKumTowerList LibFixSub

section Attach
variable {R : Type} (P : R → Prop)

def attachL : (l : List R) → (∀ x, x ∈ l → P x) → List (Subtype P)
  | [], _ => []
  | a :: l, h => ⟨a, h a (List.Mem.head l)⟩ :: attachL l (fun x hx => h x (List.Mem.tail a hx))

theorem len_attach : ∀ (l : List R) (h : ∀ x, x ∈ l → P x), (attachL P l h).length = l.length
  | [], _ => rfl
  | a :: l, h => congrArg (· + 1) (len_attach l (fun x hx => h x (List.Mem.tail a hx)))

theorem mem_attach (s : Subtype P) : ∀ (l : List R) (h : ∀ x, x ∈ l → P x), s.1 ∈ l → s ∈ attachL P l h
  | [], _, hs => nomatch hs
  | a :: l, h, hs => by
    cases hs with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_attach s l _ h')

theorem val_mem (s : Subtype P) : ∀ (l : List R) (h : ∀ x, x ∈ l → P x), s ∈ attachL P l h → s.1 ∈ l
  | [], _, hs => nomatch hs
  | a :: l, h, hs => by
    cases hs with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (val_mem s l _ h')

theorem dist_attach : ∀ (l : List R) (h : ∀ x, x ∈ l → P x), LibPoly.Dist l → LibPoly.Dist (attachL P l h)
  | [], _, _ => trivial
  | a :: l, h, hd =>
    ⟨fun b hb e => hd.1 b.1 (val_mem P b l _ hb) (congrArg Subtype.val e),
     dist_attach l (fun x hx => h x (List.Mem.tail a hx)) hd.2⟩

def subDec (d : DecidableEq R) : DecidableEq (Subtype P) := fun a b =>
  match d a.1 b.1 with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse (fun e => h (congrArg Subtype.val e))

end Attach

/-- **The fixed subfield of size p^n.** -/
theorem fix_fd {R : Type} (G : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz G + 1 = (G.p1 + 1) ^ D) (hDk : D = n * k) :
    ∃ H : FFData (Fix G.K G.p1 n), H.p1 = G.p1 ∧ usz H + 1 = (G.p1 + 1) ^ n := by
  letI : DecidableEq R := G.dec
  let Q := (G.p1 + 1) ^ n
  let P : R → Prop := fun x => pw G.K x Q = x
  let fl := filt (fun x => @decide (pw G.K x Q = x) (G.dec _ _)) G.els
  have hfl : ∀ x, x ∈ fl → P x := fun x hx => of_decide_eq_true (mem_filt hx).2
  let K' := fixR G.K G.p1 G.hp G.hch n
  let d' : DecidableEq (Fix G.K G.p1 n) := subDec P G.dec
  let els' : List (Fix G.K G.p1 n) := attachL P fl hfl
  have hcomp : ∀ s, s ∈ els' := fun s =>
    mem_attach P s fl hfl (filt_mem (G.comp s.1) (decide_eq_true s.2))
  have hdist : LibPoly.Dist els' := dist_attach P fl hfl (dist_filt _ G.dist)
  have hcount : fl.length = Q := LibFixCount.fix_count G n D k hn hD hDk
  have hlen : (erase d' K'.zero els').length + 1 = Q := by
    rw [← len_eq, len_erase d' K'.zero (hcomp _) hdist, len_eq]; exact (len_attach P fl hfl).trans hcount
  have hN1 : 1 ≤ G.p1 := by
    cases h : G.p1 with
    | zero =>
      have hc := G.hch
      rw [h] at hc
      exact absurd (show G.K.one = G.K.zero by rw [show G.K.one = G.K.add G.K.one G.K.zero by lib_ring]; exact hc) G.one_ne
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  obtain ⟨n1, hn1⟩ := LibASStep.ex_succ n hn
  have hQ2 : 2 ≤ Q := by show 2 ≤ (G.p1 + 1) ^ n; rw [hn1]; exact LibASTrace.two_le_pow G.p1 hN1 n1
  obtain ⟨e', he'⟩ := LibASStep.ex_two Q hQ2
  have hU : (erase d' K'.zero els').length = e' + 1 := Nat.succ.inj (by show (erase d' K'.zero els').length + 1 = e' + 1 + 1; rw [hlen, he'])
  refine ⟨FFData.mk K' d' els' hcomp hdist (fix_nozd G.K G.p1 G.hp G.hch G.nozd n)
    (fun h => G.one_ne (congrArg Subtype.val h)) (fun x hx => ?_) G.p1 G.hp (fix_char G.K G.p1 G.hp G.hch n) n hlen, rfl, hlen⟩
  have hx0 : x ≠ K'.zero := ne_of_mem_erase d' K'.zero hx
  have hx0' : x.1 ≠ G.K.zero := fun h => hx0 (Subtype.ext h)
  rw [hU]
  apply Subtype.ext
  rw [val_pw]
  have hxQ : pw G.K x.1 ((e' + 1) + 1) = x.1 := by rw [show e' + 1 + 1 = e' + 2 from rfl, ← he']; exact x.2
  exact LibResSymInt.prime_fer G.K G.nozd (e' + 1) x.1 hx0' hxQ

/-- **Finite fields of every size p^n** (p odd). -/
theorem exact_ff (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 ≤ n) :
    ∃ T : Type, ∃ H : FFData T, H.p1 = LibEulerCrit.k m ∧ usz H + 1 = (LibEulerCrit.k m + 1) ^ n := by
  have hU : usz (LibFpData.fpData m hp) + 1 = (LibFpData.fpData m hp).p1 + 1 := by
    show (erase _ _ _).length + 1 = _; rw [LibFpData.fpData_U]; rfl
  obtain ⟨T, G, hpG, D, k, hD, hG⟩ := LibMixTower.deg_mult (LibFpData.fpData m hp) hU n n (Nat.le_refl n) hn
  have hG' : usz G + 1 = (G.p1 + 1) ^ D := by rw [hpG]; exact hG
  obtain ⟨H, hpH, hH⟩ := fix_fd G n D k hn hG' hD
  exact ⟨_, H, hpH.trans hpG, by rw [hH, hpG]; rfl⟩

/-- **Finite fields of every size 2^n.** -/
theorem exact_ff2 (n : Nat) (hn : 1 ≤ n) :
    ∃ T : Type, ∃ H : FFData T, H.p1 = 1 ∧ usz H + 1 = 2 ^ n := by
  obtain ⟨T, G, hpG, D, k, hD, hG⟩ := LibMixTower.deg_mult LibF2Data.f2Data rfl n n (Nat.le_refl n) hn
  have hG' : usz G + 1 = (G.p1 + 1) ^ D := by rw [hpG]; exact hG
  obtain ⟨H, hpH, hH⟩ := fix_fd G n D k hn hG' hD
  exact ⟨_, H, hpH.trans hpG, by rw [hH, hpG]; rfl⟩

end LibFixFD

#print axioms LibFixFD.dist_attach
#print axioms LibFixFD.fix_fd
#print axioms LibFixFD.exact_ff
#print axioms LibFixFD.exact_ff2

#print axioms LibFixFD.len_attach
#print axioms LibFixFD.mem_attach
#print axioms LibFixFD.val_mem
