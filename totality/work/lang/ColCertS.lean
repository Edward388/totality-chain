/-
  lang/ColCertS — T21 tool: **sparse representation certificates** (for levels whose dense column checks exceed memory).
  A sparse coefficient list s = [(g₀, c₀), (g₁, c₁), …] means: skip g₀ rows, coefficient c₀, skip g₁ rows, c₁, …
    dense        the dense list (zeros between the entries)
    slc          Σ c_k r_k computed only over the listed rows
    nth0_slc     every coordinate of slc s M equals that of lcomb (dense s) M
    RepS, repS   the certificate e_c = Σ_k a_ck r_k + Σ_i g_ci w_i with sparse a, and the same conclusion as ColCert8.rep
                 for the dense lists (As = Ss.map dense)
    repSB, repS_of, repS_app, repS_cat   Boolean check and gluing of column chunks (as RepSplit)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.RepSplit

namespace ColCertS

open ColCert2 ColCert6 ColCert8

/-- the dense list of a sparse list. -/
def dense : List (Nat × Int) → List Int
  | [] => []
  | (g, c) :: s => zerosN g ++ (c :: dense s)

/-- the sparse combination Σ c_k r_k over the listed rows. -/
def slc : List (Nat × Int) → List (List Int) → List Int
  | [], _ => []
  | (g, c) :: s, M =>
    match M.drop g with
    | [] => []
    | w :: ws => vadd (vsc c w) (slc s ws)

theorem lcomb_nil : ∀ l : List Int, lcomb l [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem zero_add_mul (a b : Int) : 0 * a + b = b := by lib_int

/-- skipping g zero coefficients is dropping g rows (coordinatewise). -/
theorem zl : ∀ (g : Nat) (l : List Int) (M : List (List Int)) (j : Nat),
    nth0 (lcomb (zerosN g ++ l) M) j = nth0 (lcomb l (M.drop g)) j
  | 0, _, _, _ => rfl
  | g + 1, l, [], j => by
    show nth0 (lcomb (0 :: (zerosN g ++ l)) []) j = nth0 (lcomb l []) j
    rw [lcomb_nil, lcomb_nil]
  | g + 1, l, w :: ws, j => by
    show nth0 (vadd (vsc 0 w) (lcomb (zerosN g ++ l) ws)) j = nth0 (lcomb l (ws.drop g)) j
    rw [nth0_vadd, nth0_vsc, zl g l ws j]
    exact zero_add_mul _ _

theorem slc_cons (g : Nat) (c : Int) (s : List (Nat × Int)) (M : List (List Int)) (w : List Int) (ws : List (List Int))
    (h : M.drop g = w :: ws) : slc ((g, c) :: s) M = vadd (vsc c w) (slc s ws) := by
  show (match M.drop g with
    | [] => []
    | w :: ws => vadd (vsc c w) (slc s ws)) = vadd (vsc c w) (slc s ws)
  rw [h]

theorem slc_nil (g : Nat) (c : Int) (s : List (Nat × Int)) (M : List (List Int)) (h : M.drop g = []) :
    slc ((g, c) :: s) M = [] := by
  show (match M.drop g with
    | [] => []
    | w :: ws => vadd (vsc c w) (slc s ws)) = []
  rw [h]

/-- **sparse = dense, coordinatewise.** -/
theorem nth0_slc : ∀ (s : List (Nat × Int)) (M : List (List Int)) (j : Nat),
    nth0 (slc s M) j = nth0 (lcomb (dense s) M) j
  | [], _, _ => rfl
  | (g, c) :: s, M, j => by
    show nth0 (slc ((g, c) :: s) M) j = nth0 (lcomb (zerosN g ++ (c :: dense s)) M) j
    rw [zl g (c :: dense s) M j]
    cases hd : M.drop g with
    | nil =>
      rw [slc_nil g c s M hd]
      rfl
    | cons w ws =>
      rw [slc_cons g c s M w ws hd]
      show nth0 (vadd (vsc c w) (slc s ws)) j = nth0 (vadd (vsc c w) (lcomb (dense s) ws)) j
      rw [nth0_vadd, nth0_vadd, nth0_slc s ws j]

/-- the sparse certificate, row by row. -/
def RepS (M Ws : List (List Int)) : List (List (Nat × Int)) → List (List Int) → List (List Int) → Prop
  | [], [], [] => True
  | a :: As, g :: G, u :: U => vadd (slc a M) (lcomb g Ws) = u ∧ RepS M Ws As G U
  | [], [], _ :: _ => False
  | [], _ :: _, [] => False
  | [], _ :: _, _ :: _ => False
  | _ :: _, [], [] => False
  | _ :: _, [], _ :: _ => False
  | _ :: _, _ :: _, [] => False

theorem comb (P Q R U' X Y : Int) (c : Int) (hu : U' = P + Q) (ih : X + Y = R) :
    c * P + X + (c * Q + Y) = c * U' + R := by
  rw [hu, ← ih]
  lib_int

/-- **representation from a sparse certificate** (the conclusion of ColCert8.rep for the dense lists). -/
theorem repS (M Ws : List (List Int)) : ∀ (As : List (List (Nat × Int))) (G U : List (List Int)), RepS M Ws As G U →
    ∀ (x : List Int) (j : Nat),
    nth0 (lcomb (lcomb x (As.map dense)) M) j + nth0 (lcomb (lcomb x G) Ws) j = nth0 (lcomb x U) j := by
  intro As
  induction As with
  | nil =>
    intro G U h x j
    cases G with
    | nil =>
      cases U with
      | nil => cases x <;> rfl
      | cons _ _ => exact h.elim
    | cons _ _ =>
      cases U with
      | nil => exact h.elim
      | cons _ _ => exact h.elim
  | cons a As ih =>
    intro G U h x j
    cases G with
    | nil =>
      cases U with
      | nil => exact h.elim
      | cons _ _ => exact h.elim
    | cons g G =>
      cases U with
      | nil => exact h.elim
      | cons u U =>
        cases x with
        | nil => rfl
        | cons c xs =>
          show nth0 (lcomb (vadd (vsc c (dense a)) (lcomb xs (As.map dense))) M) j
              + nth0 (lcomb (vadd (vsc c g) (lcomb xs G)) Ws) j
            = nth0 (vadd (vsc c u) (lcomb xs U)) j
          have ih' := ih G U h.2 xs j
          have hu : nth0 u j = nth0 (lcomb (dense a) M) j + nth0 (lcomb g Ws) j := by
            rw [← h.1, nth0_vadd, nth0_slc]
          rw [nth0_lcomb_vadd, nth0_lcomb_vadd, nth0_lcomb_vsc, nth0_lcomb_vsc, nth0_vadd, nth0_vsc]
          exact comb _ _ _ _ _ _ c hu ih'

/-- Boolean check of RepS. -/
def repSB (M Ws : List (List Int)) : List (List (Nat × Int)) → List (List Int) → List (List Int) → Bool
  | [], [], [] => true
  | a :: As, g :: G, u :: U => decide (vadd (slc a M) (lcomb g Ws) = u) && repSB M Ws As G U
  | [], [], _ :: _ => false
  | [], _ :: _, [] => false
  | [], _ :: _, _ :: _ => false
  | _ :: _, [], [] => false
  | _ :: _, [], _ :: _ => false
  | _ :: _, _ :: _, [] => false

theorem repS_of (M Ws : List (List Int)) :
    ∀ (As : List (List (Nat × Int))) (G U : List (List Int)), repSB M Ws As G U = true → RepS M Ws As G U
  | [], [], [], _ => True.intro
  | a :: As, g :: G, u :: U, h =>
    let hh := band_split (decide (vadd (slc a M) (lcomb g Ws) = u)) (repSB M Ws As G U) h
    And.intro (of_decide_eq_true hh.1) (repS_of M Ws As G U hh.2)
  | [], [], _ :: _, h => Bool.noConfusion h
  | [], _ :: _, [], h => Bool.noConfusion h
  | [], _ :: _, _ :: _, h => Bool.noConfusion h
  | _ :: _, [], [], h => Bool.noConfusion h
  | _ :: _, [], _ :: _, h => Bool.noConfusion h
  | _ :: _, _ :: _, [], h => Bool.noConfusion h

/-- concatenation of sparse certificates. -/
theorem repS_app (M Ws : List (List Int)) (A₂ : List (List (Nat × Int))) (G₂ U₂ : List (List Int))
    (h₂ : RepS M Ws A₂ G₂ U₂) :
    ∀ (A₁ : List (List (Nat × Int))) (G₁ U₁ : List (List Int)), RepS M Ws A₁ G₁ U₁ →
      RepS M Ws (A₁ ++ A₂) (G₁ ++ G₂) (U₁ ++ U₂)
  | [], [], [], _ => h₂
  | _ :: A, _ :: G, _ :: U, h => And.intro h.1 (repS_app M Ws A₂ G₂ U₂ h₂ A G U h.2)
  | [], [], _ :: _, h => False.elim h
  | [], _ :: _, [], h => False.elim h
  | [], _ :: _, _ :: _, h => False.elim h
  | _ :: _, [], [], h => False.elim h
  | _ :: _, [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h

/-- gluing a chunk of columns (as RepSplit.repC_cat). -/
theorem repS_cat (M Ws : List (List Int)) (A₁ A₂ : List (List (Nat × Int))) (G₁ G₂ I : List (List Int)) (s k : Nat)
    (h₁ : RepS M Ws A₁ G₁ ((I.drop s).take k)) (h₂ : RepS M Ws A₂ G₂ (I.drop (k + s))) :
    RepS M Ws (A₁ ++ A₂) (G₁ ++ G₂) (I.drop s) :=
  have e₂ : RepS M Ws A₂ G₂ ((I.drop s).drop k) := (congrArg (RepS M Ws A₂ G₂) (RepSplit.drop_drop s k I)).mpr h₂
  (congrArg (RepS M Ws (A₁ ++ A₂) (G₁ ++ G₂)) (RepSplit.take_append_drop k (I.drop s))).mp
    (repS_app M Ws A₂ G₂ _ e₂ A₁ G₁ _ h₁)

end ColCertS

#print axioms ColCertS.dense
#print axioms ColCertS.slc
#print axioms ColCertS.lcomb_nil
#print axioms ColCertS.zero_add_mul
#print axioms ColCertS.zl
#print axioms ColCertS.slc_cons
#print axioms ColCertS.slc_nil
#print axioms ColCertS.nth0_slc
#print axioms ColCertS.RepS
#print axioms ColCertS.comb
#print axioms ColCertS.repS
#print axioms ColCertS.repSB
#print axioms ColCertS.repS_of
#print axioms ColCertS.repS_app
#print axioms ColCertS.repS_cat
