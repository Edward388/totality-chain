/-
  T179, sequentialization, part 2. found/Seq2 — realizations: derivations
  built from the links of a net N. Rz B Γ is a derivation whose vertices
  are the list B and whose conclusions are the vertices Γ (in this order);
  its rules use N's own axiom, ⊗ and ⅋ links, and exchange. Every
  realization gives an MLL derivation of the labels (toD), and a
  conclusion can be moved to the end by exchanges.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Seq1

namespace Found

namespace SQ

open PN

variable (N : Net)

inductive Rz : List Nat → List Nat → Type where
  | ax (u v k : Nat) (hu : N.kd u = .atm) (huv : N.ax u = v) (lu : N.lab u = .pos k) (lv : N.lab v = .neg k) :
      Rz [u, v] [u, v]
  | ten (T : Nat) {B1 B2 Γ Δ : List Nat} (hT : N.kd T = .ten)
      (hl : N.lab T = .tensor (N.lab (N.lc T)) (N.lab (N.rc T)))
      (r1 : Rz B1 (Γ ++ [N.lc T])) (r2 : Rz B2 (Δ ++ [N.rc T])) : Rz (T :: (B1 ++ B2)) (Γ ++ Δ ++ [T])
  | par (P : Nat) {B Γ : List Nat} (hP : N.kd P = .par)
      (hl : N.lab P = .par (N.lab (N.lc P)) (N.lab (N.rc P)))
      (r : Rz B (Γ ++ [N.lc P, N.rc P])) : Rz (P :: B) (Γ ++ [P])
  | exch {B : List Nat} (Γ Δ : List Nat) (a b : Nat) (r : Rz B (Γ ++ [a, b] ++ Δ)) : Rz B (Γ ++ [b, a] ++ Δ)

/-! ## list lemmas -/

theorem app_assocN {α : Type} : (a b c : List α) → (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assocN a b c)

theorem app_nilN {α : Type} : (a : List α) → a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nilN a)

def mapF (f : Nat → F) : List Nat → List F
  | [] => []
  | a :: l => f a :: mapF f l

theorem mapF_app (f : Nat → F) : (a b : List Nat) → mapF f (a ++ b) = mapF f a ++ mapF f b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (mapF_app f a b)

def castD {Γ Γ' : List F} (e : Γ = Γ') (d : D Γ) : D Γ' := e ▸ d

/-- every realization is an MLL derivation of the labels -/
def toD : {B Γ : List Nat} → Rz N B Γ → D (mapF N.lab Γ)
  | _, _, .ax u v k _ _ lu lv => castD (by show [F.pos k, F.neg k] = [N.lab u, N.lab v]; rw [lu, lv]) (D.ax k)
  | _, _, @Rz.ten _ T _ _ Γ Δ _ hl r1 r2 =>
    castD (by rw [mapF_app, mapF_app]; show _ = _ ++ [N.lab T]; rw [hl])
      (D.tensor (castD (mapF_app N.lab Γ [N.lc T]) (toD r1)) (castD (mapF_app N.lab Δ [N.rc T]) (toD r2)))
  | _, _, @Rz.par _ P _ Γ _ hl r =>
    castD (by rw [mapF_app]; show _ = _ ++ [N.lab P]; rw [hl]) (D.par (castD (mapF_app N.lab Γ [N.lc P, N.rc P]) (toD r)))
  | _, _, .exch Γ Δ a b r =>
    castD (by rw [mapF_app, mapF_app]; rfl)
      (D.exch (castD (by rw [mapF_app, mapF_app]; rfl : mapF N.lab (Γ ++ [a, b] ++ Δ) = mapF N.lab Γ ++ [N.lab a, N.lab b] ++ mapF N.lab Δ) (toD r)))

/-! ## moving a conclusion to the end -/

def castR {B Γ Γ' : List Nat} (e : Γ = Γ') (r : Rz N B Γ) : Rz N B Γ' := e ▸ r

def toEnd {B : List Nat} (Γ : List Nat) (x : Nat) : (Δ : List Nat) → Rz N B (Γ ++ [x] ++ Δ) → Rz N B (Γ ++ Δ ++ [x])
  | [], r => castR N (by rw [app_nilN, app_nilN]) r
  | y :: Δ, r =>
    castR N (by rw [app_assocN Γ [y] Δ]; rfl)
      (toEnd (Γ ++ [y]) x Δ (castR N (by rw [app_assocN Γ [y] [x]]; rfl)
        (Rz.exch Γ Δ x y (castR N (by rw [app_assocN Γ [x] (y :: Δ), app_assocN Γ [x, y] Δ]; rfl) r))))

theorem split_mem {x : Nat} : {l : List Nat} → x ∈ l → ∃ a b, l = a ++ [x] ++ b
  | _ :: l, .head _ => ⟨[], l, rfl⟩
  | y :: _, .tail _ m => match split_mem m with
    | ⟨a, b, e⟩ => ⟨y :: a, b, by rw [e]; rfl⟩

theorem mem_app_iff {x : Nat} : (a b : List Nat) → (x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b)
  | [], _ => ⟨fun m => .inr m, fun h => h.elim (fun m => nomatch m) id⟩
  | y :: a, b => ⟨fun m => match m with
      | .head _ => .inl (.head _)
      | .tail _ m' => ((mem_app_iff a b).1 m').elim (fun h => .inl (.tail _ h)) .inr,
    fun h => h.elim (fun m => match m with
        | .head _ => .head _
        | .tail _ m' => .tail _ ((mem_app_iff a b).2 (.inl m')))
      (fun m => .tail _ ((mem_app_iff a b).2 (.inr m)))⟩

/-- a conclusion can be moved to the end -/
theorem move_end {B Γ : List Nat} (r : Rz N B Γ) {x : Nat} (hx : x ∈ Γ) :
    ∃ Γ', (∀ y, y ∈ Γ' ++ [x] ↔ y ∈ Γ) ∧ Nonempty (Rz N B (Γ' ++ [x])) :=
  match split_mem hx with
  | ⟨a, b, e⟩ => ⟨a ++ b,
    fun y =>
      have L : y ∈ (a ++ b) ++ [x] ↔ (y ∈ a ∨ y ∈ b) ∨ y ∈ [x] :=
        (mem_app_iff _ _).trans ⟨fun h => h.elim (fun m => .inl ((mem_app_iff a b).1 m)) .inr,
          fun h => h.elim (fun m => .inl ((mem_app_iff a b).2 m)) .inr⟩
      have R : y ∈ Γ ↔ (y ∈ a ∨ y ∈ [x]) ∨ y ∈ b := by
        rw [e]
        exact (mem_app_iff _ _).trans ⟨fun h => h.elim (fun m => .inl ((mem_app_iff a [x]).1 m)) .inr,
          fun h => h.elim (fun m => .inl ((mem_app_iff a [x]).2 m)) .inr⟩
      L.trans (Iff.trans ⟨fun h => h.elim (fun h' => h'.elim (fun m => .inl (.inl m)) (fun m => .inr m)) (fun m => .inl (.inr m)),
        fun h => h.elim (fun h' => h'.elim (fun m => .inl (.inl m)) (fun m => .inr m)) (fun m => .inl (.inr m))⟩ R.symm),
    ⟨toEnd N a x b (castR N e r)⟩⟩

end SQ

end Found

#print axioms Found.SQ.toD
#print axioms Found.SQ.toEnd
#print axioms Found.SQ.move_end
#print axioms Found.SQ.app_assocN
#print axioms Found.SQ.app_nilN
#print axioms Found.SQ.mapF_app
#print axioms Found.SQ.split_mem
#print axioms Found.SQ.mem_app_iff
