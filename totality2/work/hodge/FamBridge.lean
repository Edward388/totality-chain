/-
  hodge/FamBridge.lean — T41 cycle 2018 (goal G865e): from balance to the rank certificate. For a list xs of residues
  mod M (the first n − 1 elements of F′_p), a last element ℓ ∉ xs, unit columns C, and a list S with entries in xs or
  ℓ that is balanced at every t ∈ C (2·T_t(S) = |S|·M), the counts g_x = #x(S) (x ∈ xs) and e = #ℓ(S) satisfy the
  certificate equations A g = −e·cl (A = rows 2⟨t x⟩ − M, cl = 2⟨t ℓ⟩ − M); with a certificate B A = d I, B cl = −d·1
  (hodge/FamCert<p>), MailletLin2.affine_fix gives
    fam_counts   every x ∈ xs occurs in S exactly as often as ℓ,
  i.e. a balanced subset of F′_p is ∅ or all of F′_p: F′_p is indecomposable (G865 for p = 15, 29, 43).
  Lean 4 core, hand proofs, no axioms; the per-x facts row_t · e_y are finite checks (rfl in the instance file).
-/
import hodge.MailletLin2
import hodge.MailletBridge

namespace FamBridge
open LibInt MailletLin MailletLin1 MailletLin2 MailletBridge

/-- counts of the elements of xs in S -/
def gv (xs S : List Nat) : List Int := xs.map (fun x => (cnt x S : Int))
/-- indicator of y on xs -/
def ev (xs : List Nat) (y : Nat) : List Int := xs.map (fun x => ind (Nat.beq x y))
/-- the all-ones vector -/
def ones : Nat → List Int
  | 0 => []
  | n + 1 => 1 :: ones n

theorem gv_nil : ∀ xs : List Nat, gv xs [] = zeros xs.length
  | [] => rfl
  | _ :: xs => by
    show ((0 : Nat) : Int) :: gv xs [] = 0 :: zeros xs.length
    rw [gv_nil xs]; rfl

theorem gv_cons (y : Nat) (S : List Nat) : ∀ xs : List Nat, gv xs (y :: S) = addV (gv xs S) (ev xs y)
  | [] => rfl
  | x :: xs => by
    show ((cond (Nat.beq x y) 1 0 + cnt x S : Nat) : Int) :: gv xs (y :: S)
      = ((cnt x S : Int) + ind (Nat.beq x y)) :: addV (gv xs S) (ev xs y)
    rw [gv_cons y S xs, natCast_add, cond_cast]
    generalize ind (Nat.beq x y) = a
    generalize ((cnt x S : Nat) : Int) = u
    have e : a + u = u + a := by lib_int
    rw [e]

theorem len_ones : ∀ n : Nat, (ones n).length = n
  | 0 => rfl
  | n + 1 => by show (ones n).length + 1 = n + 1; rw [len_ones n]

theorem len_gv (xs S : List Nat) : (gv xs S).length = xs.length := len_map _ xs
theorem len_ev (xs : List Nat) (y : Nat) : (ev xs y).length = xs.length := len_map _ xs

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_eq a b e) h

/-- Σ_{y∈S} (2⟨t y⟩ − M) splits into the xs part and the ℓ part. -/
theorem sumT_split (M t ℓ : Nat) (xs : List Nat)
    (hrow : ∀ y, y ∈ xs → dot (rowA M t xs) (ev xs y) = 2 * (((t * y) % M : Nat) : Int) - (M : Int))
    (hl : dot (rowA M t xs) (ev xs ℓ) = 0) (hne : ∀ y, y ∈ xs → ℓ ≠ y) :
    ∀ S : List Nat, (∀ y, y ∈ S → y ∈ xs ∨ y = ℓ) →
      sumT M t S = dot (rowA M t xs) (gv xs S) + (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)) * (cnt ℓ S : Int)
  | [], _ => by
    rw [gv_nil]
    show (0 : Int) = dot (rowA M t xs) (zeros xs.length) + _ * ((0 : Nat) : Int)
    rw [dot_zeros_right]
    generalize (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)) = c
    show (0 : Int) = 0 + c * 0
    lib_int
  | y :: S, hS => by
    have ih := sumT_split M t ℓ xs hrow hl hne S (fun z hz => hS z (List.Mem.tail _ hz))
    show (2 * (((t * y) % M : Nat) : Int) - (M : Int)) + sumT M t S
      = dot (rowA M t xs) (gv xs (y :: S)) + _ * ((cond (Nat.beq ℓ y) 1 0 + cnt ℓ S : Nat) : Int)
    rw [gv_cons, dot_addV_r _ _ _ (by rw [len_gv, len_ev]), natCast_add, cond_cast, ih]
    cases hS y (List.Mem.head _) with
    | inl hy =>
      rw [hrow y hy, beq_false_of_ne (hne y hy)]
      show _ = _ + _ + _ * ((0 : Int) + _)
      generalize dot (rowA M t xs) (gv xs S) = P
      generalize (2 * (((t * y) % M : Nat) : Int) - (M : Int)) = a
      generalize (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)) = c
      generalize ((cnt ℓ S : Nat) : Int) = k
      lib_int
    | inr hy =>
      subst hy
      rw [hl, beq_refl]
      show _ = _ + _ * ((1 : Int) + _)
      generalize dot (rowA M t xs) (gv xs S) = P
      generalize (2 * (((t * y) % M : Nat) : Int) - (M : Int)) = c
      generalize ((cnt y S : Nat) : Int) = k
      lib_int

/-- mv over a mapped row family -/
theorem mv_map (row : Nat → List Int) (g : List Int) : ∀ C : List Nat,
    mv (C.map row) g = C.map (fun t => dot (row t) g)
  | [] => rfl
  | t :: C => by
    show dot (row t) g :: mv (C.map row) g = dot (row t) g :: C.map (fun t => dot (row t) g)
    rw [mv_map row g C]

theorem smul_smul (a b : Int) : ∀ v : List Int, smul a (smul b v) = smul (a * b) v
  | [] => rfl
  | x :: xs => by
    show (a * (b * x)) :: smul a (smul b xs) = (a * b * x) :: smul (a * b) xs
    rw [smul_smul a b xs]
    have e : a * (b * x) = a * b * x := by lib_int
    rw [e]

theorem len_smul' (c : Int) (v : List Int) : (smul c v).length = v.length := len_smul c v

theorem smul_cancel (d : Int) (hd : d ≠ 0) : ∀ u v : List Int, u.length = v.length → smul d u = smul d v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: xs, y :: ys, hl, h => by
    have h1 : d * x = d * y := List.cons.inj h |>.1
    have h2 : smul d xs = smul d ys := List.cons.inj h |>.2
    have h3 : d * (x - y) = 0 := by
      have e : d * (x - y) = d * x - d * y := by lib_int
      rw [e, h1]; lib_int
    have hxy : x = y := by
      cases int_noZD d (x - y) h3 with
      | inl h => exact absurd h hd
      | inr h =>
        calc x = (x - y) + y := by lib_int
          _ = 0 + y := by rw [h]; rfl
          _ = y := by lib_int
    rw [hxy, smul_cancel d hd xs ys (Nat.succ.inj hl) h2]

/-- the certificate equations, column by column -/
theorem cols_eq (M ℓ : Nat) (xs : List Nat) (g : List Int) (e : Int) :
    ∀ C : List Nat, (∀ t, t ∈ C → dot (rowA M t xs) g = -e * (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int))) →
      C.map (fun t => dot (rowA M t xs) g) = smul (-e) (C.map (fun t => 2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)))
  | [], _ => rfl
  | t :: C, h => by
    show dot (rowA M t xs) g :: C.map (fun t => dot (rowA M t xs) g)
      = (-e * (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int))) :: smul (-e) (C.map (fun t => 2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)))
    rw [h t (List.Mem.head _), cols_eq M ℓ xs g e C (fun t' ht' => h t' (List.Mem.tail _ ht'))]

/-- **A balanced list over xs ∪ {ℓ} has equal counts.** -/
theorem fam_counts (M ℓ : Nat) (xs C : List Nat) (d : Int) (hd : d ≠ 0) (B : List (List Int))
    (hA : allLen xs.length (C.map (fun t => rowA M t xs)) = true)
    (hc : lcs xs.length B (C.map (fun t => rowA M t xs)) = sid d xs.length)
    (hW : mv B (C.map (fun t => 2 * (((t * ℓ) % M : Nat) : Int) - (M : Int))) = smul (-d) (ones xs.length))
    (hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs → dot (rowA M t xs) (ev xs y) = 2 * (((t * y) % M : Nat) : Int) - (M : Int))
    (hl : ∀ t, t ∈ C → dot (rowA M t xs) (ev xs ℓ) = 0) (hne : ∀ y, y ∈ xs → ℓ ≠ y)
    (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = ℓ)
    (hbal : ∀ t, t ∈ C → tsum M t S + tsum M t S = S.length * M) :
    gv xs S = smul (cnt ℓ S : Int) (ones xs.length) := by
  have eqs : mv (C.map (fun t => rowA M t xs)) (gv xs S)
      = smul (-(cnt ℓ S : Int)) (C.map (fun t => 2 * (((t * ℓ) % M : Nat) : Int) - (M : Int))) := by
    rw [mv_map]
    apply cols_eq
    intro t ht
    have sp := sumT_split M t ℓ xs (hrow t ht) (hl t ht) hne S hS
    rw [sumT_zero M t S (hbal t ht)] at sp
    generalize dot (rowA M t xs) (gv xs S) = P at sp ⊢
    generalize (2 * (((t * ℓ) % M : Nat) : Int) - (M : Int)) = c at sp ⊢
    generalize ((cnt ℓ S : Nat) : Int) = k at sp ⊢
    have e : P = P + c * k - c * k := by lib_int
    rw [e, ← sp]; lib_int
  have af := affine_fix xs.length d (-(cnt ℓ S : Int)) _ B hA hc _ _ hW (gv xs S) (len_gv xs S) eqs
  rw [smul_smul] at af
  have e1 : -(cnt ℓ S : Int) * -d = d * (cnt ℓ S : Int) := by lib_int
  rw [e1, ← smul_smul] at af
  have hlen1 : (smul (cnt ℓ S : Int) (ones xs.length)).length = (ones xs.length).length := len_smul _ _
  have hlen : (gv xs S).length = (smul (cnt ℓ S : Int) (ones xs.length)).length := by
    rw [len_gv, hlen1, len_ones]
  exact smul_cancel d hd _ _ hlen af

end FamBridge

#print axioms FamBridge.gv_nil
#print axioms FamBridge.gv_cons
#print axioms FamBridge.len_ones
#print axioms FamBridge.len_gv
#print axioms FamBridge.len_ev
#print axioms FamBridge.beq_false_of_ne
#print axioms FamBridge.sumT_split
#print axioms FamBridge.mv_map
#print axioms FamBridge.smul_smul
#print axioms FamBridge.len_smul'
#print axioms FamBridge.smul_cancel
#print axioms FamBridge.cols_eq
#print axioms FamBridge.fam_counts
