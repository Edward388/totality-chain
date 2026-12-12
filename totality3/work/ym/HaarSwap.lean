/-
  ym/HaarSwap — T45C-g7a step 3 (Fubini for two links): exchanging the variables of the first two links of the
  polynomial model (v ↔ v + B for v < B, B = 2N²) does not change the two-link Haar integral integN 2.
    sw, swapP        the exchange of the two blocks of variables, on variables and on polynomials
    ev_swapP         evP ρ (swapP F) = evP (ρ ∘ sw) F
    blk0, blk1       the blocks 0 and 1 of a monomial in plain form
    sw_blk0, sw_blk1 the exchange swaps the two blocks
    integN2_swap     integN 2 (swapP F) = integN 2 F
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarGenP

namespace HaarSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

/-! ## Boolean comparisons -/

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) h) (Nat.not_succ_le_self a)

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_f {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl b)

/-! ## the exchange -/

def sw (B v : Nat) : Nat := cond (Nat.blt v B) (v + B) (cond (Nat.blt v (B + B)) (v - B) v)

def swapP (B : Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map (sw B)))

theorem evMono_map (ρ : Nat → Q) (f : Nat → Nat) : ∀ m : List Nat, evMono ρ (m.map f) = evMono (fun v => ρ (f v)) m
  | [] => rfl
  | v :: m => congrArg (mulQ (ρ (f v))) (evMono_map ρ f m)

theorem ev_swapP (ρ : Nat → Q) (B : Nat) : ∀ F : MP, evP ρ (swapP B F) = evP (fun v => ρ (sw B v)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map (sw B)))) (evP ρ (swapP B r)) = addQ (mulQ c (evMono (fun v => ρ (sw B v)) m)) _
    rw [evMono_map, ev_swapP ρ B r]

/-! ## the two blocks -/

def bp0 (B : Nat) (m : List Nat) : List Nat := m.filter (fun v => Nat.blt v B)

def bp1 (B : Nat) (m : List Nat) : List Nat := (m.filter (fun v => Nat.ble B v && Nat.blt v (B + B))).map (fun v => v - B)

theorem filter_congr' (p q : Nat → Bool) (e : ∀ v, p v = q v) : ∀ m : List Nat, m.filter p = m.filter q
  | [] => rfl
  | v :: m => by
    cases h : p v with
    | true => rw [filter_cons_t m h, filter_cons_t m ((e v).symm.trans h), filter_congr' p q e m]
    | false => rw [filter_cons_f m h, filter_cons_f m ((e v).symm.trans h), filter_congr' p q e m]

theorem map_congr' (f g : Nat → Nat) (e : ∀ v, f v = g v) : ∀ m : List Nat, m.map f = m.map g
  | [] => rfl
  | v :: m => by show f v :: m.map f = g v :: m.map g; rw [e v, map_congr' f g e m]

theorem blk0 (B : Nat) (m : List Nat) : blockPart B 0 m = bp0 B m := by
  show (m.filter (fun v => Nat.ble (0 * B) v && Nat.blt v ((0 + 1) * B))).map (fun v => v - 0 * B) = _
  rw [filter_congr' (fun v => Nat.ble (0 * B) v && Nat.blt v ((0 + 1) * B)) (fun v => Nat.blt v B) (fun v => by
    show (Nat.ble (0 * B) v && Nat.blt v ((0 + 1) * B)) = Nat.blt v B
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    cases v <;> rfl)]
  rw [map_congr' (fun v => v - 0 * B) (fun v => v - 0) (fun v => by
    show v - 0 * B = v - 0
    rw [Nat.zero_mul]) _, map_sub0]
  rfl

theorem blk1 (B : Nat) (m : List Nat) : blockPart B 1 m = bp1 B m := by
  show (m.filter (fun v => Nat.ble (1 * B) v && Nat.blt v ((1 + 1) * B))).map (fun v => v - 1 * B) = _
  rw [filter_congr' (fun v => Nat.ble (1 * B) v && Nat.blt v ((1 + 1) * B)) (fun v => Nat.ble B v && Nat.blt v (B + B))
    (fun v => by
      show (Nat.ble (1 * B) v && Nat.blt v ((1 + 1) * B)) = (Nat.ble B v && Nat.blt v (B + B))
      rw [succ_mul' 1 B, Nat.one_mul])]
  exact map_congr' (fun v => v - 1 * B) (fun v => v - B) (fun v => by
    show v - 1 * B = v - B
    rw [Nat.one_mul]) _

/-! ## the exchange swaps the blocks -/

theorem sw_lo (B v : Nat) (h : v < B) : sw B v = v + B := by
  show cond (Nat.blt v B) _ _ = _; rw [blt_t h]; rfl

theorem sw_mid (B u : Nat) (h : u < B) : sw B (u + B) = u := by
  show cond (Nat.blt (u + B) B) _ (cond (Nat.blt (u + B) (B + B)) _ _) = _
  rw [blt_f (Nat.le_add_left B u), blt_t (Nat.add_lt_add_right h B)]
  exact LibNatSub.add_sub_r u B

theorem sw_hi (B v : Nat) (h : B + B ≤ v) : sw B v = v := by
  show cond (Nat.blt v B) _ (cond (Nat.blt v (B + B)) _ _) = _
  rw [blt_f (Nat.le_trans (Nat.le_add_right B B) h), blt_f h]; rfl

theorem p1_f_lo {B v : Nat} (h : v < B) : (Nat.ble B v && Nat.blt v (B + B)) = false := by rw [ble_f h]; rfl

theorem p1_f_hi {B v : Nat} (h : B + B ≤ v) : (Nat.ble B v && Nat.blt v (B + B)) = false := by
  rw [blt_f h]; cases Nat.ble B v <;> rfl

theorem p1_t {B u : Nat} (h : u < B) : (Nat.ble B (u + B) && Nat.blt (u + B) (B + B)) = true := by
  rw [ble_t (Nat.le_add_left B u), blt_t (Nat.add_lt_add_right h B)]; rfl

theorem f0_t {B a : Nat} (l : List Nat) (h : Nat.blt a B = true) :
    List.filter (fun v => Nat.blt v B) (a :: l) = a :: List.filter (fun v => Nat.blt v B) l :=
  filter_cons_t (p := fun v => Nat.blt v B) (a := a) l h

theorem f0_f {B a : Nat} (l : List Nat) (h : Nat.blt a B = false) :
    List.filter (fun v => Nat.blt v B) (a :: l) = List.filter (fun v => Nat.blt v B) l :=
  filter_cons_f (p := fun v => Nat.blt v B) (a := a) l h

theorem f1_t {B a : Nat} (l : List Nat) (h : (Nat.ble B a && Nat.blt a (B + B)) = true) :
    List.filter (fun v => Nat.ble B v && Nat.blt v (B + B)) (a :: l) = a :: List.filter (fun v => Nat.ble B v && Nat.blt v (B + B)) l :=
  filter_cons_t (p := fun v => Nat.ble B v && Nat.blt v (B + B)) (a := a) l h

theorem f1_f {B a : Nat} (l : List Nat) (h : (Nat.ble B a && Nat.blt a (B + B)) = false) :
    List.filter (fun v => Nat.ble B v && Nat.blt v (B + B)) (a :: l) = List.filter (fun v => Nat.ble B v && Nat.blt v (B + B)) l :=
  filter_cons_f (p := fun v => Nat.ble B v && Nat.blt v (B + B)) (a := a) l h

/-- the three ranges of a variable -/
theorem cases3 (B v : Nat) : v < B ∨ (∃ u, u < B ∧ v = u + B) ∨ B + B ≤ v := by
  cases Nat.lt_or_ge v B with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨u, hu⟩ := LibNatSub.le_ex h
    have hu' : v = u + B := hu.trans (Nat.add_comm _ _)
    cases Nat.lt_or_ge u B with
    | inl hl => exact Or.inr (Or.inl ⟨u, hl, hu'⟩)
    | inr hr => exact Or.inr (Or.inr (by rw [hu', Nat.add_comm u B]; exact Nat.add_le_add_left hr B))

theorem sw_blk0 (B : Nat) : ∀ m : List Nat, bp0 B (m.map (sw B)) = bp1 B m
  | [] => rfl
  | v :: m => by
    have ih := sw_blk0 B m
    unfold bp0 bp1 at ih ⊢
    show List.filter _ (sw B v :: m.map (sw B)) = List.map _ (List.filter _ (v :: m))
    rcases cases3 B v with h | ⟨u, hu, e⟩ | h
    · rw [sw_lo B v h, f0_f _ (blt_f (Nat.le_add_left B v)), f1_f _ (p1_f_lo h)]; exact ih
    · rw [e, sw_mid B u hu, f0_t _ (blt_t hu), f1_t _ (p1_t hu)]
      show u :: _ = (u + B - B) :: _
      rw [LibNatSub.add_sub_r u B, ih]
    · rw [sw_hi B v h, f0_f _ (blt_f (Nat.le_trans (Nat.le_add_right B B) h)), f1_f _ (p1_f_hi h)]
      exact ih

theorem sw_blk1 (B : Nat) : ∀ m : List Nat, bp1 B (m.map (sw B)) = bp0 B m
  | [] => rfl
  | v :: m => by
    have ih := sw_blk1 B m
    unfold bp0 bp1 at ih ⊢
    show List.map _ (List.filter _ (sw B v :: m.map (sw B))) = List.filter _ (v :: m)
    rcases cases3 B v with h | ⟨u, hu, e⟩ | h
    · rw [sw_lo B v h, f1_t _ (p1_t h), f0_t _ (blt_t h)]
      show (v + B - B) :: _ = v :: _
      rw [LibNatSub.add_sub_r v B, ih]
    · rw [e, sw_mid B u hu, f1_f _ (p1_f_lo hu), f0_f _ (blt_f (Nat.le_add_left B u))]; exact ih
    · rw [sw_hi B v h, f1_f _ (p1_f_hi h), f0_f _ (blt_f (Nat.le_trans (Nat.le_add_right B B) h))]
      exact ih

/-! ## the two-link integral -/

section
variable (G : GG) (h : MP → Q)

theorem integMono2 (m : List Nat) :
    integMonoN G h 2 m = mulQ (h [(oneQ, bp0 (2 * G.N * G.N) m)]) (mulQ (h [(oneQ, bp1 (2 * G.N * G.N) m)]) oneQ) := by
  show mulQ (h [(oneQ, blockPart (2 * G.N * G.N) 0 m)]) (mulQ (h [(oneQ, blockPart (2 * G.N * G.N) 1 m)]) oneQ) = _
  rw [blk0, blk1]

/-- **Fubini for two links: the exchange of the blocks does not change the integral** -/
theorem integN2_swap : ∀ F : MP, integN G h 2 (swapP (2 * G.N * G.N) F) = integN G h 2 F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h 2 (m.map (sw (2 * G.N * G.N))))) (integN G h 2 (swapP (2 * G.N * G.N) r)) =
      addQ (mulQ c (integMonoN G h 2 m)) (integN G h 2 r)
    rw [integMono2, integMono2, sw_blk0, sw_blk1, integN2_swap r]
    generalize h [(oneQ, bp0 (2 * G.N * G.N) m)] = x
    generalize h [(oneQ, bp1 (2 * G.N * G.N) m)] = y
    show ratR.add (ratR.mul c (ratR.mul y (ratR.mul x ratR.one))) _ = ratR.add (ratR.mul c (ratR.mul x (ratR.mul y ratR.one))) _
    lib_ring

end

end HaarSwap

#print axioms HaarSwap.ev_swapP
#print axioms HaarSwap.blk0
#print axioms HaarSwap.blk1
#print axioms HaarSwap.sw_blk0
#print axioms HaarSwap.sw_blk1
#print axioms HaarSwap.integMono2
#print axioms HaarSwap.integN2_swap
