/-
  lib/acc/AccShortGL.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case with short seeds): the
  static hypotheses of AccFqShape / AccShortBits for the layered circuit glOf S R ps kd B t L of an ACC0 formula when
  every layer uses the one prime k + 1 (kd = k and every listed prime is k): every layer has prime k (allK_glOf), tuple
  length t (allT_glOf), fan-ins at most B with |S| gates (layOK_glOf), and its bounds bdOf E satisfy B1 and BX X with
      X = Eb k t E · (depth 5 + depth (8 B (k + 1)) + 1)      (b1_glOf, bx_glOf).
    kAt_one, allK_glOf, allT_glOf      one prime, one t
    mem_nthL, fan_layerAux, layOK_glOf fan-ins and number of gates
    depth_BP, b1_glOf, bx_glOf         the layer bounds in log scale
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShortBits

namespace LibAccShortGL
open LibMod LibZp LibAccMultilin LibAccLayerC LibAccTopMajC LibAccFqCirc LibAccMajShort LibAccFqShape LibAccMajFinal
  LibAccToLCGL LibAccTimedSlots LibAccToLCShape LibAccPrimeList LibAccDepthBd LibAccDNBound LibAccB3Cube LibAccAmpDepth
  LibAccDepthLog LibAccLayerNormP LibAccLayerDeg LibAccTopMajS LibAccToLC LibAccGoodMajor

theorem kAt_one (R : Nat) (ps : List Nat) (k kd : Nat) (hkd : kd = k) (hps : ∀ i, i < R → nthD ps i = k) :
    ∀ l, kAt R ps kd l = k
  | 0 => hkd
  | L + 1 => by
    show (match Nat.blt (md (R + 1) L) R with | true => nthD ps (md (R + 1) L) | false => kd) = k
    cases hb : Nat.blt (md (R + 1) L) R with
    | true => exact hps _ (lt_of_blt hb)
    | false => exact hkd

theorem allK_glOf (S : List Slot) (R : Nat) (ps : List Nat) (k kd n t : Nat) (hkd : kd = k)
    (hps : ∀ i, i < R → nthD ps i = k) : ∀ L, AllK k (glOf S R ps kd n t L)
  | 0 => trivial
  | L + 1 => ⟨kAt_one R ps k kd hkd hps (L + 1), allK_glOf S R ps k kd n t hkd hps L⟩

theorem allT_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) : ∀ L, AllT t (glOf S R ps kd n t L)
  | 0 => trivial
  | L + 1 => ⟨rfl, allT_glOf S R ps kd n t L⟩

theorem mem_nthL : ∀ (gs : List LG) (g : LG), g ∈ gs → ∃ i, nthL gs i = some g
  | _ :: _, _, List.Mem.head _ => ⟨0, rfl⟩
  | _ :: gs, g, List.Mem.tail _ h => match mem_nthL gs g h with | ⟨i, hi⟩ => ⟨i + 1, hi⟩

theorem fan_layer (S : List Slot) (B l : Nat) (hB : 1 ≤ B) (hW : AllSl (fun s => s.2.2.length ≤ B) S) :
    ∀ g, g ∈ layerOf S l → g.2.length ≤ B := fun g hg =>
  match mem_nthL _ g hg with
  | ⟨i, hi⟩ =>
    match nthL_layerAux l S 0 i g hi with
    | ⟨h1, h2⟩ => by rw [h2, Nat.zero_add]; exact gateAt_len B l i _ hB (hW i h1)

theorem layOK_glOf (S : List Slot) (R : Nat) (ps : List Nat) (k kd B t : Nat) (hkd : kd = k)
    (hps : ∀ i, i < R → nthD ps i = k) (hB : 1 ≤ B) (hW : AllSl (fun s => s.2.2.length ≤ B) S) :
    ∀ L, LayOK k B S.length (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => ⟨kAt_one R ps k kd hkd hps (L + 1), Nat.le_refl B, Nat.le_of_eq (len_layerAux (L + 1) 0 S),
      fan_layer S B (L + 1) hB hW, layOK_glOf S R ps k kd B t hkd hps hB hW L⟩

theorem depth_BP (B k t E : Nat) :
    depth (5 * BP B k t E) ≤ Eb k t E * (depth 5 + depth (8 * B * (k + 1)) + 1) := by
  have h1 := le_Eb3 k t E
  have h2 : depth (BP B k t E) ≤ Eb k t E * depth (8 * B * (k + 1)) := depth_pow' _ _ h1
  have h3 : depth 5 ≤ Eb k t E * depth 5 :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1)
  refine Nat.le_trans (depth_mul 5 _) (Nat.le_trans (Nat.add_le_add h3 h2) ?_)
  refine Nat.le_trans (Nat.le_add_right _ (Eb k t E)) (Nat.le_of_eq ?_)
  generalize Eb k t E = a; lib_nat

theorem b1_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t E : Nat) (hB : 1 ≤ B) :
    ∀ L, B1 (bdOf E (glOf S R ps kd B t L))
  | 0 => trivial
  | L + 1 => ⟨one_le_BP B _ t E hB, b1_glOf S R ps kd B t E hB L⟩

theorem bx_glOf (S : List Slot) (R : Nat) (ps : List Nat) (k kd B t E : Nat) (hkd : kd = k)
    (hps : ∀ i, i < R → nthD ps i = k) :
    ∀ L (σ : List (List (List Nat))), BX (Eb k t E * (depth 5 + depth (8 * B * (k + 1)) + 1))
      (layT (glOf S R ps kd B t L) σ) (bdOf E (glOf S R ps kd B t L))
  | 0, _ => trivial
  | L + 1, σ => by
    have hk := kAt_one R ps k kd hkd hps (L + 1)
    refine ⟨?_, ?_, bx_glOf S R ps k kd B t E hkd hps L (tlS σ)⟩
    · show Eb (kAt R ps kd (L + 1)) t E ≤ _
      rw [hk]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))
    · show depth (5 * BP B (kAt R ps kd (L + 1)) t E) ≤ _
      rw [hk]; exact depth_BP B k t E

end LibAccShortGL

#print axioms LibAccShortGL.kAt_one
#print axioms LibAccShortGL.allK_glOf
#print axioms LibAccShortGL.allT_glOf
#print axioms LibAccShortGL.mem_nthL
#print axioms LibAccShortGL.fan_layer
#print axioms LibAccShortGL.layOK_glOf
#print axioms LibAccShortGL.depth_BP
#print axioms LibAccShortGL.b1_glOf
#print axioms LibAccShortGL.bx_glOf
