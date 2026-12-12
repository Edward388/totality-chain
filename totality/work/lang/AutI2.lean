/-
  lang/AutI2 — Gal(ℚ(i)/ℚ) = {id, conj} as a GalFin.GalExt (P1b4).
    embQI       the embedding ℚ → ℚ(i) (the root 0 of x goes to 0)
    fix_all     every automorphism of ℚ(i) fixes ℚ
    not_same    id ≠ conj (x − (−x) = 2x is not 0 in ℚ(i))
    galI        GalExt nfQ nfI embQI with G = [idI, conjI]
  Lean 4 core plus lang/AutI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.AutI

namespace AutI2

open NumField ZPDeg3 GaussEv GalFin NFQ AutI

/-- ℚ → ℚ(i). -/
def embQI : Emb nfQ nfI := ⟨[], 1, Nat.le_refl 1, zero_of_ev _ rfl⟩

/-- every automorphism of ℚ(i) fixes the image of ℚ. -/
theorem fix_all (σ : Aut nfI) : FixE embQI σ := fun _ => rfl

theorem not_same01 : SameAut idI conjI → False := fun h =>
  Nat.noConfusion (Int.ofNat.inj (h 1 : Int.ofNat 2 = Int.ofNat 0))

theorem not_same10 : SameAut conjI idI → False := fun h =>
  Int.noConfusion (h 1 : Int.negSucc 1 = Int.ofNat 0)

theorem lt2 (i : Nat) : i + 2 < 2 → False := fun h =>
  Nat.not_succ_le_zero i (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

theorem nodupI : ∀ i j : Nat, ∀ hi : i < [idI, conjI].length, ∀ hj : j < [idI, conjI].length,
    SameAut ([idI, conjI].get ⟨i, hi⟩) ([idI, conjI].get ⟨j, hj⟩) → i = j
  | 0, 0, _, _, _ => rfl
  | 1, 1, _, _, _ => rfl
  | 0, 1, _, _, h => absurd h not_same01
  | 1, 0, _, _, h => absurd h not_same10
  | i + 2, _, hi, _, _ => absurd hi (lt2 i)
  | 0, j + 2, _, hj, _ => absurd hj (lt2 j)
  | 1, j + 2, _, hj, _ => absurd hj (lt2 j)

/-- **Gal(ℚ(i)/ℚ) = {id, conj}**. -/
def galI : GalExt nfQ nfI embQI where
  G := [idI, conjI]
  fix := fun σ _ => fix_all σ
  all := fun σ _ => match aut_class σ with
    | Or.inl h => ⟨idI, List.Mem.head _, h⟩
    | Or.inr h => ⟨conjI, List.Mem.tail _ (List.Mem.head _), h⟩
  card := rfl
  nodup := nodupI

end AutI2

#print axioms AutI2.embQI
#print axioms AutI2.fix_all
#print axioms AutI2.not_same01
#print axioms AutI2.not_same10
#print axioms AutI2.lt2
#print axioms AutI2.nodupI
#print axioms AutI2.galI
