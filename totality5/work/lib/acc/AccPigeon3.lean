/-
  lib/acc/AccPigeon3.lean — T46 shared library (round 1461): the counting step of Smolensky's lower bound. If every
  vector of F_3^k is the image of some element of a list D, then 3^k <= |D| (surj_count); with D = all coefficient
  vectors of length M this gives k <= M (pow3_cancel). Generic first-copy removal and pairwise distinctness for any
  type with a reflexive Boolean equality (sub_lenG), the list of all vectors of F_3^k (allV3) and its size 3^k.
    rmG, len_rmG, mem_rmG, DistG, sub_lenG
    eqV, eqV_refl, eqV_eq, allV3, len_allV3, mem_allV3, dist_allV3
    mapG, surj_count, pow3_cancel, surj_dim
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircApx3

namespace LibAccPigeon3
open LibAccAnf3 LibAccSubsetSum3

section
variable {α : Type} (eq : α → α → Bool)

def rmG (s : α) : List α → List α
  | [] => []
  | g :: G => match eq g s with
    | true => G
    | false => g :: rmG s G

theorem len_rmG (hrefl : ∀ a, eq a a = true) (s : α) : ∀ G : List α, s ∈ G → (rmG eq s G).length + 1 = G.length
  | [], h => absurd h List.not_mem_nil
  | g :: G, h => by
    cases e : eq g s with
    | true => show (match eq g s with | true => G | false => g :: rmG eq s G).length + 1 = G.length + 1; rw [e]
    | false =>
      show (match eq g s with | true => G | false => g :: rmG eq s G).length + 1 = G.length + 1
      rw [e]
      cases h with
      | head => rw [hrefl] at e; exact Bool.noConfusion e
      | tail _ h' => show (rmG eq s G).length + 1 + 1 = G.length + 1; rw [len_rmG hrefl s G h']

theorem mem_rmG (s t : α) (hts : eq t s = false) : ∀ G : List α, t ∈ G → t ∈ rmG eq s G
  | [], h => absurd h List.not_mem_nil
  | g :: G, h => by
    show t ∈ (match eq g s with | true => G | false => g :: rmG eq s G)
    cases h with
    | head => rw [hts]; exact List.Mem.head _
    | tail _ h' =>
      cases eq g s with
      | true => exact h'
      | false => exact List.Mem.tail g (mem_rmG s t hts G h')

inductive DistG : List α → Prop
  | nil : DistG []
  | cons {s : α} {L : List α} : (∀ t, t ∈ L → eq t s = false) → DistG L → DistG (s :: L)

theorem sub_lenG (hrefl : ∀ a, eq a a = true) : ∀ (L G : List α), DistG eq L → (∀ s, s ∈ L → s ∈ G) → L.length ≤ G.length
  | [], _, _, _ => Nat.zero_le _
  | s :: L, G, hD, hs => by
    cases hD with
    | cons hne hL =>
      have hsG := hs s (List.Mem.head L)
      have ih := sub_lenG hrefl L (rmG eq s G) hL (fun t ht => mem_rmG eq s t (hne t ht) G (hs t (List.Mem.tail s ht)))
      rw [← len_rmG eq hrefl s G hsG]
      exact Nat.succ_le_succ ih

end

def eqV : List Z3 → List Z3 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: u, b :: v => eq3 a b && eqV u v

theorem eqV_refl : ∀ v : List Z3, eqV v v = true
  | [] => rfl
  | a :: v => by
    show (eq3 a a && eqV v v) = true
    rw [eqV_refl v]; cases a <;> rfl

def consAll3 (a : Z3) : List (List Z3) → List (List Z3)
  | [] => []
  | v :: V => (a :: v) :: consAll3 a V

def allV3 : Nat → List (List Z3)
  | 0 => [[]]
  | k + 1 => consAll3 .z0 (allV3 k) ++ (consAll3 .z1 (allV3 k) ++ consAll3 .z2 (allV3 k))

theorem len_consAll3 (a : Z3) : ∀ V : List (List Z3), (consAll3 a V).length = V.length
  | [] => rfl
  | _ :: V => congrArg Nat.succ (len_consAll3 a V)

theorem lenV_app : ∀ A B : List (List Z3), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenV_app A B, Nat.succ_add]

theorem len_allV3 : ∀ k, (allV3 k).length = 3 ^ k
  | 0 => rfl
  | k + 1 => by
    show (consAll3 .z0 (allV3 k) ++ (consAll3 .z1 (allV3 k) ++ consAll3 .z2 (allV3 k))).length = 3 ^ k * 3
    rw [lenV_app, lenV_app, len_consAll3, len_consAll3, len_consAll3, len_allV3 k]
    generalize 3 ^ k = w; lib_nat

theorem mem_consAll3 (a : Z3) (v : List Z3) : ∀ V : List (List Z3), v ∈ V → (a :: v) ∈ consAll3 a V
  | [], h => absurd h List.not_mem_nil
  | u :: V, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_consAll3 a v V h')

theorem memV_app_l (v : List Z3) : ∀ A B : List (List Z3), v ∈ A → v ∈ A ++ B
  | [], _, h => absurd h List.not_mem_nil
  | a :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (memV_app_l v A B h')

theorem memV_app_r (v : List Z3) : ∀ A B : List (List Z3), v ∈ B → v ∈ A ++ B
  | [], _, h => h
  | a :: A, B, h => List.Mem.tail a (memV_app_r v A B h)

/-- every vector of length k occurs. -/
theorem mem_allV3 : ∀ (v : List Z3), v ∈ allV3 v.length
  | [] => List.Mem.head _
  | a :: v => by
    show a :: v ∈ consAll3 .z0 (allV3 v.length) ++ (consAll3 .z1 (allV3 v.length) ++ consAll3 .z2 (allV3 v.length))
    have h := mem_allV3 v
    cases a with
    | z0 => exact memV_app_l _ _ _ (mem_consAll3 _ v _ h)
    | z1 => exact memV_app_r _ _ _ (memV_app_l _ _ _ (mem_consAll3 _ v _ h))
    | z2 => exact memV_app_r _ _ _ (memV_app_r _ _ _ (mem_consAll3 _ v _ h))

theorem memV_app_inv (v : List Z3) : ∀ A B : List (List Z3), v ∈ A ++ B → v ∈ A ∨ v ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ h' =>
      cases memV_app_inv v A B h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h1 => exact Or.inr h1

theorem mem_consAll3_inv (a : Z3) (v : List Z3) : ∀ V : List (List Z3), v ∈ consAll3 a V →
    Exists fun u => u ∈ V ∧ v = a :: u
  | [], h => absurd h List.not_mem_nil
  | u :: V, h => by
    cases h with
    | head => exact ⟨u, List.Mem.head V, rfl⟩
    | tail _ h' =>
      obtain ⟨w, hw, e⟩ := mem_consAll3_inv a v V h'
      exact ⟨w, List.Mem.tail u hw, e⟩

theorem dist_consAll3 (a : Z3) : ∀ V : List (List Z3), DistG eqV V → DistG eqV (consAll3 a V)
  | [], _ => DistG.nil
  | u :: V, hD => by
    cases hD with
    | cons hne hV =>
      refine DistG.cons (fun t ht => ?_) (dist_consAll3 a V hV)
      obtain ⟨w, hw, e⟩ := mem_consAll3_inv a t V ht
      rw [e]
      show (eq3 a a && eqV w u) = false
      rw [hne w hw]; cases eq3 a a <;> rfl

theorem dist_appV : ∀ A B : List (List Z3), DistG eqV A → DistG eqV B →
    (∀ a b, a ∈ A → b ∈ B → eqV b a = false) → DistG eqV (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, hA, hB, hx => by
    cases hA with
    | cons hne hA' =>
      refine DistG.cons (fun t ht => ?_) (dist_appV A B hA' hB (fun a' b ha hb => hx a' b (List.Mem.tail a ha) hb))
      cases memV_app_inv t A B ht with
      | inl h => exact hne t h
      | inr h => exact hx a t (List.Mem.head A) h

theorem cross (a b : Z3) (hab : eq3 b a = false) (V W : List (List Z3)) :
    ∀ u w, u ∈ consAll3 a V → w ∈ consAll3 b W → eqV w u = false := fun u w hu hw => by
  obtain ⟨u', _, eu⟩ := mem_consAll3_inv a u V hu
  obtain ⟨w', _, ew⟩ := mem_consAll3_inv b w W hw
  rw [eu, ew]
  show (eq3 b a && eqV w' u') = false
  rw [hab]; rfl

theorem dist_allV3 : ∀ k, DistG eqV (allV3 k)
  | 0 => DistG.cons (fun _ h => absurd h List.not_mem_nil) DistG.nil
  | k + 1 => by
    have h := dist_allV3 k
    refine dist_appV _ _ (dist_consAll3 _ _ h) (dist_appV _ _ (dist_consAll3 _ _ h) (dist_consAll3 _ _ h)
      (cross _ _ rfl _ _)) (fun u w hu hw => ?_)
    cases memV_app_inv w _ _ hw with
    | inl h1 => exact cross _ _ rfl _ _ u w hu h1
    | inr h1 => exact cross _ _ rfl _ _ u w hu h1

def mapG {β : Type} (φ : β → List Z3) : List β → List (List Z3)
  | [] => []
  | b :: D => φ b :: mapG φ D

theorem len_mapG {β : Type} (φ : β → List Z3) : ∀ D : List β, (mapG φ D).length = D.length
  | [] => rfl
  | _ :: D => congrArg Nat.succ (len_mapG φ D)

theorem mem_mapG {β : Type} (φ : β → List Z3) (b : β) : ∀ D : List β, b ∈ D → φ b ∈ mapG φ D
  | [], h => absurd h List.not_mem_nil
  | c :: D, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_mapG φ b D h')

/-- **if every vector of F_3^k is hit, then 3^k <= |D|.** -/
theorem surj_count {β : Type} (k : Nat) (φ : β → List Z3) (D : List β)
    (hs : ∀ v : List Z3, v.length = k → Exists fun b => b ∈ D ∧ φ b = v) : 3 ^ k ≤ D.length := by
  rw [← len_allV3 k, ← len_mapG φ D]
  refine sub_lenG eqV eqV_refl _ _ (dist_allV3 k) (fun v hv => ?_)
  have hl : v.length = k := by
    have : ∀ j (w : List Z3), w ∈ allV3 j → w.length = j := by
      intro j
      induction j with
      | zero => intro w hw; cases hw with
        | head => rfl
        | tail _ h' => exact absurd h' List.not_mem_nil
      | succ j ih =>
        intro w hw
        cases memV_app_inv w _ _ hw with
        | inl h1 => obtain ⟨u, hu, e⟩ := mem_consAll3_inv _ w _ h1; rw [e]; exact congrArg Nat.succ (ih u hu)
        | inr h1 =>
          cases memV_app_inv w _ _ h1 with
          | inl h2 => obtain ⟨u, hu, e⟩ := mem_consAll3_inv _ w _ h2; rw [e]; exact congrArg Nat.succ (ih u hu)
          | inr h2 => obtain ⟨u, hu, e⟩ := mem_consAll3_inv _ w _ h2; rw [e]; exact congrArg Nat.succ (ih u hu)
    exact this k v hv
  obtain ⟨b, hb, e⟩ := hs v hl
  rw [← e]; exact mem_mapG φ b D hb

theorem pow3_lt (a : Nat) : 3 ^ a < 3 ^ (a + 1) := by
  show 3 ^ a < 3 ^ a * 3
  have h : 0 < 3 ^ a := pos_pow_3 a
  have e : 3 ^ a * 3 = 3 ^ a + (3 ^ a + 3 ^ a) := by generalize 3 ^ a = w; lib_nat
  rw [e]
  exact Nat.lt_add_of_pos_right (Nat.add_pos_left h _)
where
  pos_pow_3 : ∀ a, 0 < 3 ^ a
    | 0 => Nat.succ_pos 0
    | a + 1 => Nat.mul_pos (pos_pow_3 a) (Nat.succ_pos 2)

theorem pow3_mono (a : Nat) : ∀ b, a ≤ b → 3 ^ a ≤ 3 ^ b
  | b, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (pow3_lt _))

/-- **3^a <= 3^b implies a <= b.** -/
theorem pow3_cancel (a b : Nat) (h : 3 ^ a ≤ 3 ^ b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr h' => exact h'
  | inl h' =>
    have := Nat.lt_of_lt_of_le (pow3_lt b) (pow3_mono (b + 1) a h')
    exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl _)

/-- **dimension count**: if every vector of F_3^k is the image of a coefficient vector of length M, then k <= M. -/
theorem surj_dim (k M : Nat) (φ : List Z3 → List Z3)
    (hs : ∀ v : List Z3, v.length = k → Exists fun c => c.length = M ∧ φ c = v) : k ≤ M := by
  refine pow3_cancel k M ?_
  rw [← len_allV3 M]
  refine surj_count k φ (allV3 M) (fun v hv => ?_)
  obtain ⟨c, hc, e⟩ := hs v hv
  refine ⟨c, ?_, e⟩
  rw [← hc]; exact mem_allV3 c

end LibAccPigeon3

#print axioms LibAccPigeon3.len_rmG
#print axioms LibAccPigeon3.mem_rmG
#print axioms LibAccPigeon3.sub_lenG
#print axioms LibAccPigeon3.eqV_refl
#print axioms LibAccPigeon3.len_consAll3
#print axioms LibAccPigeon3.lenV_app
#print axioms LibAccPigeon3.len_allV3
#print axioms LibAccPigeon3.mem_consAll3
#print axioms LibAccPigeon3.memV_app_l
#print axioms LibAccPigeon3.memV_app_r
#print axioms LibAccPigeon3.mem_allV3
#print axioms LibAccPigeon3.memV_app_inv
#print axioms LibAccPigeon3.mem_consAll3_inv
#print axioms LibAccPigeon3.dist_consAll3
#print axioms LibAccPigeon3.dist_appV
#print axioms LibAccPigeon3.cross
#print axioms LibAccPigeon3.dist_allV3
#print axioms LibAccPigeon3.len_mapG
#print axioms LibAccPigeon3.mem_mapG
#print axioms LibAccPigeon3.surj_count
#print axioms LibAccPigeon3.pow3_lt
#print axioms LibAccPigeon3.pow3_mono
#print axioms LibAccPigeon3.pow3_cancel
#print axioms LibAccPigeon3.surj_dim
