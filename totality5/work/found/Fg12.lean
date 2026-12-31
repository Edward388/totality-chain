/-
  T185 (Fagin: NP = ESO), part 12. found/Fg12 — predicates over an
  environment of quantified tuples of given lengths (most recent first):
  the environment is read from the valuation in consecutive blocks;
  quantifying a new tuple pushes it on the environment; atoms on
  concatenations of environment tuples and the tuple predicates are
  definable.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg11

namespace Found

namespace Fg

open Gt

/-- the environment tuples of lengths lens read from w -/
def readEnvL (w : Nat → Nat) : List Nat → List (List Nat)
  | [] => []
  | d :: lens => lmapG w (rangeG d) :: readEnvL (fun k => w (k + d)) lens

theorem readEnvL_congr {w w' : Nat → Nat} (h : ∀ k, w k = w' k) : (lens : List Nat) → readEnvL w lens = readEnvL w' lens
  | [] => rfl
  | d :: lens => by
    show lmapG w (rangeG d) :: readEnvL (fun k => w (k + d)) lens = lmapG w' (rangeG d) :: readEnvL (fun k => w' (k + d)) lens
    rw [lmapG_congr _ (fun k _ => h k), readEnvL_congr (w := fun k => w (k + d)) (w' := fun k => w' (k + d)) (fun k => h (k + d)) lens]

theorem readEnvL_push (w : Nat → Nat) (hs : List Nat) (lens : List Nat) :
    readEnvL (extW w hs) (lenG hs :: lens) = hs :: readEnvL w lens := by
  show lmapG (extW w hs) (rangeG (lenG hs)) :: readEnvL (fun k => extW w hs (k + lenG hs)) lens = hs :: readEnvL w lens
  rw [extW_range, readEnvL_congr (extW_off w hs) lens]

/-- the j-th environment tuple -/
def envAt : List (List Nat) → Nat → List Nat
  | [], _ => []
  | e :: _, 0 => e
  | _ :: env, j + 1 => envAt env j

/-- the variables of the j-th environment tuple -/
def idxL : List Nat → Nat → List Nat
  | [], _ => []
  | d :: _, 0 => rangeG d
  | d :: lens, j + 1 => lmapG (· + d) (idxL lens j)

theorem read_idx (w : Nat → Nat) : (lens : List Nat) → ∀ j, lmapG w (idxL lens j) = envAt (readEnvL w lens) j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | d :: lens, j + 1 => by
    show lmapG w (lmapG (· + d) (idxL lens j)) = envAt (readEnvL (fun k => w (k + d)) lens) j
    rw [lmap_lmap]
    exact read_idx (fun k => w (k + d)) lens j

/-- the concatenation of selected environment tuples -/
def selE (env : List (List Nat)) : List Nat → List Nat
  | [] => []
  | j :: sel => appG (envAt env j) (selE env sel)

def selI (lens : List Nat) : List Nat → List Nat
  | [] => []
  | j :: sel => appG (idxL lens j) (selI lens sel)

theorem lmap_appG {X Y : Type} (f : X → Y) : (l l' : List X) → lmapG f (appG l l') = appG (lmapG f l) (lmapG f l')
  | [], _ => rfl
  | x :: l, l' => by
    show f x :: lmapG f (appG l l') = f x :: appG (lmapG f l) (lmapG f l')
    rw [lmap_appG f l l']

theorem read_sel (w : Nat → Nat) (lens : List Nat) : (sel : List Nat) →
    lmapG w (selI lens sel) = selE (readEnvL w lens) sel
  | [] => rfl
  | j :: sel => by
    show lmapG w (appG (idxL lens j) (selI lens sel)) = appG (envAt (readEnvL w lens) j) (selE (readEnvL w lens) sel)
    rw [lmap_appG, read_idx, read_sel w lens sel]

/-- definable predicates of an environment of tuples of lengths lens -/
def DefFE (lens : List Nat) (P : FStr → List (List Nat) → Prop) : Prop := DefF (fun B w => P B (readEnvL w lens))

theorem defFE_congr {lens : List Nat} {P Q : FStr → List (List Nat) → Prop} (h : ∀ B env, P B env ↔ Q B env)
    (hP : DefFE lens P) : DefFE lens Q :=
  defF_congr (fun B _ => h B _) hP

theorem defFE_and {lens : List Nat} {P Q : FStr → List (List Nat) → Prop} (hP : DefFE lens P) (hQ : DefFE lens Q) :
    DefFE lens (fun B env => P B env ∧ Q B env) := defF_and hP hQ

theorem defFE_or {lens : List Nat} {P Q : FStr → List (List Nat) → Prop} (hP : DefFE lens P) (hQ : DefFE lens Q) :
    DefFE lens (fun B env => P B env ∨ Q B env) := defF_or hP hQ

theorem defFE_neg {lens : List Nat} {P : FStr → List (List Nat) → Prop} (hP : DefFE lens P) :
    DefFE lens (fun B env => ¬ P B env) := defF_neg hP

theorem defFE_ex {lens : List Nat} (d : Nat) {P : FStr → List (List Nat) → Prop} (hP : DefFE (d :: lens) P) :
    DefFE lens (fun B env => ∃ hs, lenG hs = d ∧ DigitsLt B.n hs ∧ P B (hs :: env)) :=
  defF_congr (fun B w => ⟨fun ⟨hs, hl, hd, h⟩ => ⟨hs, hl, hd, by
      have q := readEnvL_push w hs lens
      rw [hl] at q
      rw [← q]; exact h⟩,
    fun ⟨hs, hl, hd, h⟩ => ⟨hs, hl, hd, by
      have q := readEnvL_push w hs lens
      rw [hl] at q
      rw [q]; exact h⟩⟩) (defF_exT d hP)

theorem defFE_all {lens : List Nat} (d : Nat) {P : FStr → List (List Nat) → Prop} (hP : DefFE (d :: lens) P) :
    DefFE lens (fun B env => ∀ hs, lenG hs = d → DigitsLt B.n hs → P B (hs :: env)) :=
  defF_congr (fun B w => ⟨fun h hs hl hd => by
      have q := readEnvL_push w hs lens
      rw [hl] at q
      rw [← q]; exact h hs hl hd,
    fun h hs hl hd => by
      have q := readEnvL_push w hs lens
      rw [hl] at q
      rw [q]; exact h hs hl hd⟩) (defF_allT d hP)

theorem defFE_rel (lens : List Nat) (j : Nat) (sel : List Nat) :
    DefFE lens (fun B env => B.rel j (selE env sel) = true) :=
  defF_congr (fun B w => by rw [read_sel]) (defF_rel j (selI lens sel))

section TP

variable (ℓ : Nat) (B : FStr) (w : Nat → Nat)

theorem tupEq_map : (I J : List Nat) → (TupEq B w I J ↔ TupEq B (fun x => x) (lmapG w I) (lmapG w J))
  | [], [] => Iff.rfl
  | _ :: I, _ :: J => ⟨fun ⟨h1, h2⟩ => ⟨h1, (tupEq_map I J).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (tupEq_map I J).2 h2⟩⟩
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

theorem allMin_map : (I : List Nat) → (AllMin ℓ B w I ↔ AllMin ℓ B (fun x => x) (lmapG w I))
  | [] => Iff.rfl
  | _ :: I => ⟨fun ⟨h1, h2⟩ => ⟨h1, (allMin_map I).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (allMin_map I).2 h2⟩⟩

theorem allMax_map : (I : List Nat) → (AllMax ℓ B w I ↔ AllMax ℓ B (fun x => x) (lmapG w I))
  | [] => Iff.rfl
  | _ :: I => ⟨fun ⟨h1, h2⟩ => ⟨h1, (allMax_map I).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (allMax_map I).2 h2⟩⟩

theorem tupSucc_map : (I J : List Nat) → (TupSucc ℓ B w I J ↔ TupSucc ℓ B (fun x => x) (lmapG w I) (lmapG w J))
  | [], [] => Iff.rfl
  | _ :: I, _ :: J => ⟨fun h => h.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, (tupSucc_map I J).1 h2⟩)
        (fun ⟨h1, h2, h3⟩ => .inr ⟨h1, (allMax_map ℓ B w I).1 h2, (allMin_map ℓ B w J).1 h3⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, (tupSucc_map I J).2 h2⟩)
        (fun ⟨h1, h2, h3⟩ => .inr ⟨h1, (allMax_map ℓ B w I).2 h2, (allMin_map ℓ B w J).2 h3⟩)⟩
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

end TP

theorem defFE_tupEq (lens : List Nat) (a b : Nat) :
    DefFE lens (fun B env => TupEq B (fun x => x) (envAt env a) (envAt env b)) :=
  defF_congr (fun B w => by
    show _ ↔ TupEq B (fun x => x) (envAt (readEnvL w lens) a) (envAt (readEnvL w lens) b)
    rw [← read_idx, ← read_idx]; exact tupEq_map B w _ _) (defF_tupEq (idxL lens a) (idxL lens b))

theorem defFE_allMin (ℓ : Nat) (lens : List Nat) (a : Nat) :
    DefFE lens (fun B env => AllMin ℓ B (fun x => x) (envAt env a)) :=
  defF_congr (fun B w => by
    show _ ↔ AllMin ℓ B (fun x => x) (envAt (readEnvL w lens) a)
    rw [← read_idx]; exact allMin_map ℓ B w _) (defF_allMin ℓ (idxL lens a))

theorem defFE_allMax (ℓ : Nat) (lens : List Nat) (a : Nat) :
    DefFE lens (fun B env => AllMax ℓ B (fun x => x) (envAt env a)) :=
  defF_congr (fun B w => by
    show _ ↔ AllMax ℓ B (fun x => x) (envAt (readEnvL w lens) a)
    rw [← read_idx]; exact allMax_map ℓ B w _) (defF_allMax ℓ (idxL lens a))

theorem defFE_tupSucc (ℓ : Nat) (lens : List Nat) (a b : Nat) :
    DefFE lens (fun B env => TupSucc ℓ B (fun x => x) (envAt env a) (envAt env b)) :=
  defF_congr (fun B w => by
    show _ ↔ TupSucc ℓ B (fun x => x) (envAt (readEnvL w lens) a) (envAt (readEnvL w lens) b)
    rw [← read_idx, ← read_idx]; exact tupSucc_map ℓ B w _ _)
    (defF_tupSucc ℓ (idxL lens a) (idxL lens b))

theorem defFE_bigOr {lens : List Nat} {P : Nat → FStr → List (List Nat) → Prop} (hP : ∀ a, DefFE lens (P a)) (k : Nat) :
    DefFE lens (fun B env => ∃ a, a < k ∧ P a B env) := defF_bigOr hP k

theorem defFE_bigAnd {lens : List Nat} {P : Nat → FStr → List (List Nat) → Prop} (hP : ∀ a, DefFE lens (P a)) (k : Nat) :
    DefFE lens (fun B env => ∀ a, a < k → P a B env) := defF_bigAnd hP k

theorem defFE_listOr {X : Type} {lens : List Nat} {P : X → FStr → List (List Nat) → Prop} (hP : ∀ x, DefFE lens (P x))
    (l : List X) : DefFE lens (fun B env => ∃ x, x ∈ l ∧ P x B env) := defF_listOr hP l

theorem defFE_true (lens : List Nat) : DefFE lens (fun _ _ => True) := defF_true
theorem defFE_false (lens : List Nat) : DefFE lens (fun _ _ => False) := defF_false

end Fg

end Found

#print axioms Found.Fg.readEnvL_push
#print axioms Found.Fg.defFE_ex
#print axioms Found.Fg.defFE_all
#print axioms Found.Fg.defFE_rel
#print axioms Found.Fg.defFE_tupSucc
#print axioms Found.Fg.defFE_bigOr
#print axioms Found.Fg.readEnvL_congr
#print axioms Found.Fg.read_idx
#print axioms Found.Fg.lmap_appG
#print axioms Found.Fg.read_sel
#print axioms Found.Fg.defFE_congr
#print axioms Found.Fg.defFE_and
#print axioms Found.Fg.defFE_or
#print axioms Found.Fg.defFE_neg
#print axioms Found.Fg.tupEq_map
#print axioms Found.Fg.allMin_map
#print axioms Found.Fg.allMax_map
#print axioms Found.Fg.tupSucc_map
#print axioms Found.Fg.defFE_tupEq
#print axioms Found.Fg.defFE_allMin
#print axioms Found.Fg.defFE_allMax
#print axioms Found.Fg.defFE_bigAnd
#print axioms Found.Fg.defFE_listOr
#print axioms Found.Fg.defFE_true
#print axioms Found.Fg.defFE_false
