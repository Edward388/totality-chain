/-
  lib/acc/AccPigeon4.lean — T46 shared library, P vs NP cell 5' (round 1624, piece (c1) of mod3_lower2): the counting
  step of Smolensky's lower bound over the field F_4, the F_4 analogue of AccPigeon3. The list allV4 k of all vectors
  of F_4^k has 4^k pairwise distinct entries (len_allV4, mem_allV4, dist_allV4); if every vector of F_4^k is the
  image of some element of D then 4^k <= |D| (surj_count4), and if every vector of F_4^k is the image of a
  coefficient vector of length M then k <= M (surj_dim4).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPigeon3
import lib.acc.AccF4
import lib.acc.AccW5Barr

namespace LibAccPigeon4
open LibAccF4 LibAccPigeon3

def eq4 : F4 → F4 → Bool
  | .z, .z => true
  | .o, .o => true
  | .w, .w => true
  | .w2, .w2 => true
  | .z, .o => false
  | .z, .w => false
  | .z, .w2 => false
  | .o, .z => false
  | .o, .w => false
  | .o, .w2 => false
  | .w, .z => false
  | .w, .o => false
  | .w, .w2 => false
  | .w2, .z => false
  | .w2, .o => false
  | .w2, .w => false

theorem eq4_refl (a : F4) : eq4 a a = true := by cases a <;> rfl

def eqV4 : List F4 → List F4 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: u, b :: v => eq4 a b && eqV4 u v

theorem eqV4_refl : ∀ v : List F4, eqV4 v v = true
  | [] => rfl
  | a :: v => by
    show (eq4 a a && eqV4 v v) = true
    rw [eqV4_refl v, eq4_refl]; rfl

def consAll (a : F4) : List (List F4) → List (List F4)
  | [] => []
  | v :: V => (a :: v) :: consAll a V

def allV4 : Nat → List (List F4)
  | 0 => [[]]
  | k + 1 => consAll .z (allV4 k) ++ (consAll .o (allV4 k) ++ (consAll .w (allV4 k) ++ consAll .w2 (allV4 k)))

theorem len_consAll (a : F4) : ∀ V : List (List F4), (consAll a V).length = V.length
  | [] => rfl
  | _ :: V => congrArg Nat.succ (len_consAll a V)

theorem lenV_app : ∀ A B : List (List F4), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenV_app A B, Nat.succ_add]

theorem len_allV4 : ∀ k, (allV4 k).length = 4 ^ k
  | 0 => rfl
  | k + 1 => by
    show (consAll .z (allV4 k) ++ (consAll .o (allV4 k) ++ (consAll .w (allV4 k) ++ consAll .w2 (allV4 k)))).length =
      4 ^ k * 4
    rw [lenV_app, lenV_app, lenV_app, len_consAll, len_consAll, len_consAll, len_consAll, len_allV4 k]
    generalize 4 ^ k = w; lib_nat

theorem mem_consAll (a : F4) (v : List F4) : ∀ V : List (List F4), v ∈ V → (a :: v) ∈ consAll a V
  | [], h => absurd h List.not_mem_nil
  | u :: V, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_consAll a v V h')

theorem memV_app_l (v : List F4) : ∀ A B : List (List F4), v ∈ A → v ∈ A ++ B
  | [], _, h => absurd h List.not_mem_nil
  | a :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (memV_app_l v A B h')

theorem memV_app_r (v : List F4) : ∀ A B : List (List F4), v ∈ B → v ∈ A ++ B
  | [], _, h => h
  | a :: A, B, h => List.Mem.tail a (memV_app_r v A B h)

/-- every vector of length k occurs. -/
theorem mem_allV4 : ∀ (v : List F4), v ∈ allV4 v.length
  | [] => List.Mem.head _
  | a :: v => by
    show a :: v ∈ consAll .z (allV4 v.length) ++ (consAll .o (allV4 v.length) ++
      (consAll .w (allV4 v.length) ++ consAll .w2 (allV4 v.length)))
    have h := mem_allV4 v
    cases a with
    | z => exact memV_app_l _ _ _ (mem_consAll _ v _ h)
    | o => exact memV_app_r _ _ _ (memV_app_l _ _ _ (mem_consAll _ v _ h))
    | w => exact memV_app_r _ _ _ (memV_app_r _ _ _ (memV_app_l _ _ _ (mem_consAll _ v _ h)))
    | w2 => exact memV_app_r _ _ _ (memV_app_r _ _ _ (memV_app_r _ _ _ (mem_consAll _ v _ h)))

theorem memV_app_inv (v : List F4) : ∀ A B : List (List F4), v ∈ A ++ B → v ∈ A ∨ v ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ h' =>
      cases memV_app_inv v A B h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h1 => exact Or.inr h1

theorem mem_consAll_inv (a : F4) (v : List F4) : ∀ V : List (List F4), v ∈ consAll a V →
    Exists fun u => u ∈ V ∧ v = a :: u
  | [], h => absurd h List.not_mem_nil
  | u :: V, h => by
    cases h with
    | head => exact ⟨u, List.Mem.head V, rfl⟩
    | tail _ h' =>
      obtain ⟨w, hw, e⟩ := mem_consAll_inv a v V h'
      exact ⟨w, List.Mem.tail u hw, e⟩

theorem dist_consAll (a : F4) : ∀ V : List (List F4), DistG eqV4 V → DistG eqV4 (consAll a V)
  | [], _ => DistG.nil
  | u :: V, hD => by
    cases hD with
    | cons hne hV =>
      refine DistG.cons (fun t ht => ?_) (dist_consAll a V hV)
      obtain ⟨w, hw, e⟩ := mem_consAll_inv a t V ht
      rw [e]
      show (eq4 a a && eqV4 w u) = false
      rw [hne w hw]; cases eq4 a a <;> rfl

theorem dist_appV : ∀ A B : List (List F4), DistG eqV4 A → DistG eqV4 B →
    (∀ a b, a ∈ A → b ∈ B → eqV4 b a = false) → DistG eqV4 (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, hx => by
    cases hA with
    | cons hne hA' =>
      refine DistG.cons (fun t ht => ?_) (dist_appV A B hA' hB (fun a' b ha hb => hx a' b (List.Mem.tail a ha) hb))
      cases memV_app_inv t A B ht with
      | inl h => exact hne t h
      | inr h => exact hx a t (List.Mem.head A) h

theorem cross (a b : F4) (hab : eq4 b a = false) (V W : List (List F4)) :
    ∀ u w, u ∈ consAll a V → w ∈ consAll b W → eqV4 w u = false := fun u w hu hw => by
  obtain ⟨u', _, eu⟩ := mem_consAll_inv a u V hu
  obtain ⟨w', _, ew⟩ := mem_consAll_inv b w W hw
  rw [eu, ew]
  show (eq4 b a && eqV4 w' u') = false
  rw [hab]; rfl

/-- a vector of A ++ (B ++ (C ++ E)) lies in one of the four parts. -/
theorem cross3 (a : F4) (V : List (List F4)) (B C E : List (List F4))
    (hB : ∀ u w, u ∈ consAll a V → w ∈ B → eqV4 w u = false)
    (hC : ∀ u w, u ∈ consAll a V → w ∈ C → eqV4 w u = false)
    (hE : ∀ u w, u ∈ consAll a V → w ∈ E → eqV4 w u = false) :
    ∀ u w, u ∈ consAll a V → w ∈ B ++ (C ++ E) → eqV4 w u = false := fun u w hu hw => by
  cases memV_app_inv w _ _ hw with
  | inl h1 => exact hB u w hu h1
  | inr h1 =>
    cases memV_app_inv w _ _ h1 with
    | inl h2 => exact hC u w hu h2
    | inr h2 => exact hE u w hu h2

theorem dist_allV4 : ∀ k, DistG eqV4 (allV4 k)
  | 0 => DistG.cons (fun _ h => absurd h List.not_mem_nil) DistG.nil
  | k + 1 => by
    have h := dist_allV4 k
    have dW2 := dist_consAll .w2 _ h
    have dW := dist_appV _ _ (dist_consAll .w _ h) dW2 (cross _ _ rfl _ _)
    have dO := dist_appV _ _ (dist_consAll .o _ h) dW (fun u w hu hw => by
      cases memV_app_inv w _ _ hw with
      | inl h1 => exact cross _ _ rfl _ _ u w hu h1
      | inr h1 => exact cross _ _ rfl _ _ u w hu h1)
    exact dist_appV _ _ (dist_consAll .z _ h) dO
      (cross3 _ _ _ _ _ (cross _ _ rfl _ _) (cross _ _ rfl _ _) (cross _ _ rfl _ _))

def mapG {β : Type} (φ : β → List F4) : List β → List (List F4)
  | [] => []
  | b :: D => φ b :: mapG φ D

theorem len_mapG {β : Type} (φ : β → List F4) : ∀ D : List β, (mapG φ D).length = D.length
  | [] => rfl
  | _ :: D => congrArg Nat.succ (len_mapG φ D)

theorem mem_mapG {β : Type} (φ : β → List F4) (b : β) : ∀ D : List β, b ∈ D → φ b ∈ mapG φ D
  | [], h => absurd h List.not_mem_nil
  | c :: D, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_mapG φ b D h')

theorem len_mem_allV4 : ∀ (j : Nat) (w : List F4), w ∈ allV4 j → w.length = j
  | 0, w, hw => by
    cases hw with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | j + 1, w, hw => by
    have step : ∀ a : F4, w ∈ consAll a (allV4 j) → w.length = j + 1 := fun a h1 => by
      obtain ⟨u, hu, e⟩ := mem_consAll_inv _ w _ h1
      rw [e]; exact congrArg Nat.succ (len_mem_allV4 j u hu)
    cases memV_app_inv w _ _ hw with
    | inl h1 => exact step _ h1
    | inr h1 =>
      cases memV_app_inv w _ _ h1 with
      | inl h2 => exact step _ h2
      | inr h2 =>
        cases memV_app_inv w _ _ h2 with
        | inl h3 => exact step _ h3
        | inr h3 => exact step _ h3

/-- **if every vector of F_4^k is hit, then 4^k <= |D|.** -/
theorem surj_count4 {β : Type} (k : Nat) (φ : β → List F4) (D : List β)
    (hs : ∀ v : List F4, v.length = k → Exists fun b => b ∈ D ∧ φ b = v) : 4 ^ k ≤ D.length := by
  rw [← len_allV4 k, ← len_mapG φ D]
  refine sub_lenG eqV4 eqV4_refl _ _ (dist_allV4 k) (fun v hv => ?_)
  obtain ⟨b, hb, e⟩ := hs v (len_mem_allV4 k v hv)
  rw [← e]; exact mem_mapG φ b D hb

theorem pow4_lt (a : Nat) : 4 ^ a < 4 ^ (a + 1) := by
  show 4 ^ a < 4 ^ a * 4
  have h : 0 < 4 ^ a := LibAccW5Barr.four_pos a
  have e : 4 ^ a * 4 = 4 ^ a + (4 ^ a + (4 ^ a + 4 ^ a)) := by generalize 4 ^ a = w; lib_nat
  rw [e]
  exact Nat.lt_add_of_pos_right (Nat.add_pos_left h _)

/-- **4^a <= 4^b implies a <= b.** -/
theorem pow4_cancel (a b : Nat) (h : 4 ^ a ≤ 4 ^ b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr h' => exact h'
  | inl h' =>
    have := Nat.lt_of_lt_of_le (pow4_lt b) (LibAccW5Barr.pow4_le (b + 1) a h')
    exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl _)

/-- **dimension count over F_4**: if every vector of F_4^k is the image of a coefficient vector of length M, then
    k <= M. -/
theorem surj_dim4 (k M : Nat) (φ : List F4 → List F4)
    (hs : ∀ v : List F4, v.length = k → Exists fun c => c.length = M ∧ φ c = v) : k ≤ M := by
  refine pow4_cancel k M ?_
  rw [← len_allV4 M]
  refine surj_count4 k φ (allV4 M) (fun v hv => ?_)
  obtain ⟨c, hc, e⟩ := hs v hv
  refine ⟨c, ?_, e⟩
  rw [← hc]; exact mem_allV4 c

end LibAccPigeon4

#print axioms LibAccPigeon4.eq4_refl
#print axioms LibAccPigeon4.eqV4_refl
#print axioms LibAccPigeon4.len_consAll
#print axioms LibAccPigeon4.lenV_app
#print axioms LibAccPigeon4.len_allV4
#print axioms LibAccPigeon4.mem_consAll
#print axioms LibAccPigeon4.memV_app_l
#print axioms LibAccPigeon4.memV_app_r
#print axioms LibAccPigeon4.mem_allV4
#print axioms LibAccPigeon4.memV_app_inv
#print axioms LibAccPigeon4.mem_consAll_inv
#print axioms LibAccPigeon4.dist_consAll
#print axioms LibAccPigeon4.dist_appV
#print axioms LibAccPigeon4.cross
#print axioms LibAccPigeon4.cross3
#print axioms LibAccPigeon4.dist_allV4
#print axioms LibAccPigeon4.len_mapG
#print axioms LibAccPigeon4.mem_mapG
#print axioms LibAccPigeon4.len_mem_allV4
#print axioms LibAccPigeon4.surj_count4
#print axioms LibAccPigeon4.pow4_lt
#print axioms LibAccPigeon4.pow4_cancel
#print axioms LibAccPigeon4.surj_dim4
