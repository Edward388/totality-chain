/-
  hodge/PullCloseR.lean — HODGE goal HC-T3c-3g3a (the pulled-back term at two close points, needing only the
  derivatives that occur): hodge/PullClose.pull_close asks the entry conditions Ok B delta for every derivative index
  b; only b < sigma.d occurs in the symbol matrix symRows, and only those derivatives are uniformly continuous
  (IsSmooth). Here the hypothesis is restricted to b < sigma.d.
    loop_mem, mem_range       List.range by hand
    mem_app, mem_map_inv      list membership by hand
    sym_lt                    every symbol of symRows has b < sigma.d
    ok_eT_r, pull_close_r     the statement
  Lean 4 core plus hodge/PullClose. Proofs by hand.
-/
import hodge.PullClose

namespace PullCloseR
open Open.HodgeF LibRat Open.RQ LibRing BdLip GBd GDet GDetLin PullEv PullClose

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem loop_mem : ∀ (n : Nat) (acc : List Nat) (x : Nat), x ∈ List.range.loop n acc → x < n ∨ x ∈ acc
  | 0, _, _, h => Or.inr h
  | n + 1, acc, x, h => by
    cases loop_mem n (n :: acc) x h with
    | inl h1 => exact Or.inl (Nat.lt_succ_of_lt h1)
    | inr h2 =>
      cases h2 with
      | head => exact Or.inl (Nat.lt_succ_self n)
      | tail _ h3 => exact Or.inr h3

theorem mem_range (m x : Nat) (h : x ∈ List.range m) : x < m :=
  match loop_mem m [] x h with
  | Or.inl h1 => h1
  | Or.inr h2 => nomatch h2

theorem mem_app {α : Type} (a : α) : ∀ (u v : List α), a ∈ u ++ v → a ∈ u ∨ a ∈ v
  | [], _, h => Or.inr h
  | _ :: us, v, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app a us v h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_map_inv {α β : Type} (f : α → β) (y : β) : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ f x = y
  | [], h => nomatch h
  | x :: xs, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨z, hz, ez⟩ := mem_map_inv f y xs h'
      exact ⟨z, List.Mem.tail _ hz, ez⟩

/-- **Every symbol of the matrix has b < sigma.d.** -/
theorem sym_lt (σ : SSimplex) (τ : FTerm) (r : List (Bool × Nat × Nat)) (hr : r ∈ symRows σ τ)
    (x : Bool × Nat × Nat) (hx : x ∈ r) : x.2.2 < σ.d := by
  have row : ∀ (s : Bool) (l : List Nat), r ∈ l.map (fun j => (List.range σ.d).map (fun b => (s, j, b))) →
      x.2.2 < σ.d := by
    intro s l h
    obtain ⟨j, _, ej⟩ := mem_map_inv _ r l h
    rw [← ej] at hx
    obtain ⟨b, hb, eb⟩ := mem_map_inv _ x (List.range σ.d) hx
    rw [← eb]
    exact mem_range σ.d b hb
  cases mem_app r (τ.I.map (fun j => (List.range σ.d).map (fun b => (false, j, b))))
      (τ.J.map (fun j => (List.range σ.d).map (fun b => (true, j, b)))) hr with
  | inl h => exact row false τ.I h
  | inr h => exact row true τ.J h

/-- **The entry conditions for the symbols with b < sigma.d.** -/
theorem ok_eT_r (σ : SSimplex) (t t' : List Q) (n : Nat) (B δ : Q)
    (h : ∀ j b, b < σ.d → Ok B δ (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n)) :
    ∀ x : Bool × Nat × Nat, x.2.2 < σ.d → Ok B δ (eT σ t n x) (eT σ t' n x)
  | (false, j, b), hb => h j b hb
  | (true, j, b), hb =>
    ⟨gbd_conj _ _ (h j b hb).1, gbd_conj _ _ (h j b hb).2.1, by
      show GBd (gsub (gconj (nthD (σ.der b t) j zeroC n)) (gconj (nthD (σ.der b t') j zeroC n))) δ
      rw [conj_sub]
      exact gbd_conj _ _ (h j b hb).2.2⟩

/-- **pull_close with the entry conditions only for b < sigma.d.** -/
theorem pull_close_r (σ : SSimplex) (τ : FTerm) (t t' : List Q) (n : Nat) (B δ Cd Cb : Q) (hB : ratPos.nn B)
    (hδ : ratPos.nn δ) (hd : τ.I.length + τ.J.length = σ.d)
    (h : ∀ j b, b < σ.d → Ok B δ (nthD (σ.der b t) j zeroC n) (nthD (σ.der b t') j zeroC n))
    (hcc : GBd (gsub (τ.coef ((σ.map t).map (fun c => c n))) (τ.coef ((σ.map t').map (fun c => c n)))) Cd)
    (hc' : GBd (τ.coef ((σ.map t').map (fun c => c n))) Cb) :
    GBd (gsub (pullTerm σ τ t n) (pullTerm σ τ t' n))
      (A (A (M Cd (pB B σ.d)) (M Cd (pB B σ.d))) (A (M Cb (M δ (dB B ratR.one σ.d))) (M Cb (M δ (dB B ratR.one σ.d))))) := by
  have hl : (symRows σ τ).length = σ.d := (len_rows σ τ).trans hd
  have hok : ∀ r, r ∈ symRows σ τ → ∀ x, x ∈ r → Ok B δ (eT σ t n x) (eT σ t' n x) :=
    fun r hr x hx => ok_eT_r σ t t' n B δ h x (sym_lt σ τ r hr x hx)
  have db := det_bd (eT σ t n) (eT σ t' n) B δ hB hδ σ.d (symRows σ τ) hl hok
  have dl := det_lin (eT σ t n) (eT σ t' n) B δ hB hδ σ.d (symRows σ τ) hl hok
  rw [pull_ev σ τ t n, pull_ev σ τ t' n]
  exact gbd_sub_mul _ _ _ _ _ _ _ _ hcc db.1 hc' dl

end PullCloseR

#print axioms PullCloseR.loop_mem
#print axioms PullCloseR.mem_range
#print axioms PullCloseR.mem_app
#print axioms PullCloseR.mem_map_inv
#print axioms PullCloseR.sym_lt
#print axioms PullCloseR.ok_eT_r
#print axioms PullCloseR.pull_close_r
