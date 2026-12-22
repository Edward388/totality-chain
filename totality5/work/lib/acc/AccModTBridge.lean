import lib.acc.AccWalshCount5
import found.Pnp2504
import lib.NatModBridge
/-
  lib/acc/AccModTBridge.lean — T46 shared library, P vs NP cell 5' (round 306, W37). Joins window 4's Walsh-sum chain
  (AccWin5, AccWalsh5, AccWalshCount5) to window 5's table framework (found/Pnp2466, Pnp2467, Pnp2504; byte copies).
  tabOf n f is the table T ↦ f T; W_modT: the Walsh transform of window 5's MOD_5 table modT 5 n c is the table of
  T ↦ gZ c (G T), where G T = (1 + X)^(n − |T|) (1 − X)^|T| in F_3[X]/(X^5 − 1) and gZ c reads off Σ_r [c + r ≢ 0 mod 5] v_r.
  nz_ge: nz n (W n (modT 5 n 0)) + 1 ≥ nzc n (nonempty T: the entry is minus the residue-0 coefficient). mod5_gates: if
  the square of a sum of s characters equals modT 5 n 0 (a MOD_6 ∘ MOD_2 formula for MOD_5 with s bottom gates, via
  AccMod2Affine.lin_zero and Fermat), then for n = a + b + 4 some i ∈ {1, 2, 3, 4} has C(n, b + i) ≤ s^2 + 1.
    cv, F5, gZ, tabOf, tabOf_congr, tadd_tab, tsc_tab, cv_add, cv_mul2, shuf, rot5, sc5, mul_gp, mul_gm, K1, K2, mb5,
    gZ_succ, base0, W_modT, sumN, nz_tab, tot, tot_gm, tot_gp, tot_G, entry_nz, ent, sumN_ge, sumN_app, sumN_map,
    cnt_le, allF, one_allF, nz_ge, mod5_gates
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccModTBridge
open LibAccWin5 (R5 mulR gp gm one L)
open LibAccWalsh5 (G sumR allX term sumR_term)
open LibAccWalshCount5 (ch AllB cntL nzc nzW nz_count cntL_app cntL_map)
open Found.Pnp2466 (Tab tadd tsc W nzb z_add4 z_sc2 z_mul_comm sumChi zadd zmul)
open Found.Pnp2466.Z3
open Found.Pnp2467 (tmul)
open Found.Pnp2504 (mbit modT mod_sq)

abbrev FZ := Found.Pnp2466.Z3

def cv : LibAccWin5.Z3 → FZ
  | .z0 => a0
  | .z1 => a1
  | .z2 => a2

def F5 (m0 m1 m2 m3 m4 : FZ) (v : R5) : FZ :=
  zadd (zadd (zadd (zadd (zmul m0 (cv v.a0)) (zmul m1 (cv v.a1))) (zmul m2 (cv v.a2))) (zmul m3 (cv v.a3)))
    (zmul m4 (cv v.a4))

/-- Σ_r [c + r ≢ 0 mod 5] v_r. -/
def gZ (c : Nat) (v : R5) : FZ :=
  F5 (mbit 5 c) (mbit 5 (c + 1)) (mbit 5 (c + 2)) (mbit 5 (c + 3)) (mbit 5 (c + 4)) v

def tabOf : (n : Nat) → (List Bool → FZ) → Tab n
  | 0, f => f []
  | n + 1, f => (tabOf n (fun t => f (false :: t)), tabOf n (fun t => f (true :: t)))

theorem tabOf_congr : ∀ (n : Nat) (f g : List Bool → FZ), (∀ t, f t = g t) → tabOf n f = tabOf n g
  | 0, f, g, h => h []
  | n + 1, f, g, h => by
    show (tabOf n (fun t => f (false :: t)), tabOf n (fun t => f (true :: t)))
      = (tabOf n (fun t => g (false :: t)), tabOf n (fun t => g (true :: t)))
    rw [tabOf_congr n _ _ (fun t => h (false :: t)), tabOf_congr n _ _ (fun t => h (true :: t))]

theorem tadd_tab : ∀ (n : Nat) (f g : List Bool → FZ),
    tadd n (tabOf n f) (tabOf n g) = tabOf n (fun t => zadd (f t) (g t))
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (tadd n (tabOf n _) (tabOf n _), tadd n (tabOf n _) (tabOf n _)) = _
    rw [tadd_tab n, tadd_tab n]; rfl

theorem tsc_tab (c : FZ) : ∀ (n : Nat) (f : List Bool → FZ), tsc c n (tabOf n f) = tabOf n (fun t => zmul c (f t))
  | 0, _ => rfl
  | n + 1, f => by
    show (tsc c n (tabOf n _), tsc c n (tabOf n _)) = _
    rw [tsc_tab c n, tsc_tab c n]; rfl

theorem cv_add (a b : LibAccWin5.Z3) : cv (LibAccWin5.add a b) = zadd (cv a) (cv b) := by
  cases a <;> cases b <;> rfl

theorem cv_mul2 (a : LibAccWin5.Z3) : cv (LibAccWin5.mul .z2 a) = zmul a2 (cv a) := by
  cases a <;> rfl

theorem shuf (c0 c1 c2 c3 c4 b0 b1 b2 b3 b4 : FZ) :
    zadd (zadd (zadd (zadd (zadd c0 b0) (zadd c1 b1)) (zadd c2 b2)) (zadd c3 b3)) (zadd c4 b4)
      = zadd (zadd (zadd (zadd (zadd c0 c1) c2) c3) c4) (zadd (zadd (zadd (zadd b0 b1) b2) b3) b4) := by
  rw [z_add4 c0 c1 b0 b1, z_add4 (zadd c0 c1) c2 (zadd b0 b1) b2,
    z_add4 (zadd (zadd c0 c1) c2) c3 (zadd (zadd b0 b1) b2) b3,
    z_add4 (zadd (zadd (zadd c0 c1) c2) c3) c4 (zadd (zadd (zadd b0 b1) b2) b3) b4]

theorem rot5 (e x1 x2 x3 x4 : FZ) :
    zadd (zadd (zadd (zadd e x1) x2) x3) x4 = zadd (zadd (zadd (zadd x1 x2) x3) x4) e := by
  cases e <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl

theorem sc5 (x0 x1 x2 x3 x4 : FZ) :
    zmul a2 (zadd (zadd (zadd (zadd x0 x1) x2) x3) x4)
      = zadd (zadd (zadd (zadd (zmul a2 x0) (zmul a2 x1)) (zmul a2 x2)) (zmul a2 x3)) (zmul a2 x4) := by
  rw [z_sc2, z_sc2, z_sc2, z_sc2]

theorem mul_gp (v : R5) : mulR v gp = ⟨LibAccWin5.add v.a0 v.a4, LibAccWin5.add v.a1 v.a0, LibAccWin5.add v.a2 v.a1,
    LibAccWin5.add v.a3 v.a2, LibAccWin5.add v.a4 v.a3⟩ := by
  cases v with
  | mk u0 u1 u2 u3 u4 => cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

theorem mul_gm (v : R5) : mulR v gm = ⟨LibAccWin5.add v.a0 (LibAccWin5.mul .z2 v.a4),
    LibAccWin5.add v.a1 (LibAccWin5.mul .z2 v.a0), LibAccWin5.add v.a2 (LibAccWin5.mul .z2 v.a1),
    LibAccWin5.add v.a3 (LibAccWin5.mul .z2 v.a2), LibAccWin5.add v.a4 (LibAccWin5.mul .z2 v.a3)⟩ := by
  cases v with
  | mk u0 u1 u2 u3 u4 => cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

theorem K1 (m0 m1 m2 m3 m4 : FZ) (v : R5) :
    zadd (F5 m0 m1 m2 m3 m4 v) (F5 m1 m2 m3 m4 m0 v) = F5 m0 m1 m2 m3 m4 (mulR v gp) := by
  rw [mul_gp]
  show _ = zadd (zadd (zadd (zadd (zmul m0 (cv (LibAccWin5.add v.a0 v.a4))) (zmul m1 (cv (LibAccWin5.add v.a1 v.a0))))
    (zmul m2 (cv (LibAccWin5.add v.a2 v.a1)))) (zmul m3 (cv (LibAccWin5.add v.a3 v.a2)))) (zmul m4 (cv (LibAccWin5.add v.a4 v.a3)))
  rw [cv_add, cv_add, cv_add, cv_add, cv_add, z_sc2, z_sc2, z_sc2, z_sc2, z_sc2, shuf]
  unfold F5
  rw [rot5 (zmul m0 (cv v.a4))]

theorem K2 (m0 m1 m2 m3 m4 : FZ) (v : R5) :
    zadd (F5 m0 m1 m2 m3 m4 v) (zmul a2 (F5 m1 m2 m3 m4 m0 v)) = F5 m0 m1 m2 m3 m4 (mulR v gm) := by
  rw [mul_gm]
  show _ = zadd (zadd (zadd (zadd (zmul m0 (cv (LibAccWin5.add v.a0 (LibAccWin5.mul .z2 v.a4))))
    (zmul m1 (cv (LibAccWin5.add v.a1 (LibAccWin5.mul .z2 v.a0))))) (zmul m2 (cv (LibAccWin5.add v.a2 (LibAccWin5.mul .z2 v.a1)))))
    (zmul m3 (cv (LibAccWin5.add v.a3 (LibAccWin5.mul .z2 v.a2))))) (zmul m4 (cv (LibAccWin5.add v.a4 (LibAccWin5.mul .z2 v.a3))))
  rw [cv_add, cv_add, cv_add, cv_add, cv_add, cv_mul2, cv_mul2, cv_mul2, cv_mul2, cv_mul2,
    z_sc2, z_sc2, z_sc2, z_sc2, z_sc2, shuf, z_mul_comm, z_mul_comm, z_mul_comm, z_mul_comm, z_mul_comm]
  unfold F5
  rw [sc5, rot5 (zmul a2 (zmul m0 (cv v.a4)))]

theorem mb5 (c : Nat) : mbit 5 (c + 5) = mbit 5 c := by
  show cond (Nat.beq ((c + 5) % 5) 0) a0 a1 = cond (Nat.beq (c % 5) 0) a0 a1
  rw [LibNatMod.mod_eq_md (by decide : 0 < 5), LibNatMod.mod_eq_md (by decide : 0 < 5),
    show c + 5 = c + 5 * 1 by lib_nat, LibMod.md_add_mul (by decide : 0 < 5) c 1]

theorem gZ_succ (c : Nat) (v : R5) :
    gZ (c + 1) v = F5 (mbit 5 (c + 1)) (mbit 5 (c + 2)) (mbit 5 (c + 3)) (mbit 5 (c + 4)) (mbit 5 c) v := by
  show F5 (mbit 5 (c + 1)) (mbit 5 (c + 1 + 1)) (mbit 5 (c + 1 + 2)) (mbit 5 (c + 1 + 3)) (mbit 5 (c + 1 + 4)) v = _
  rw [show c + 1 + 1 = c + 2 by lib_nat, show c + 1 + 2 = c + 3 by lib_nat, show c + 1 + 3 = c + 4 by lib_nat,
    show c + 1 + 4 = c + 5 by lib_nat, mb5]

theorem base0 (m0 m1 m2 m3 m4 : FZ) : F5 m0 m1 m2 m3 m4 one = m0 := by
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> rfl

/-- **The Walsh transform of window 5's MOD_5 table is T ↦ gZ c ((1 + X)^(n−|T|) (1 − X)^|T|).** -/
theorem W_modT : ∀ (n c : Nat), W n (modT 5 n c) = tabOf n (fun t => gZ c (G t))
  | 0, c => (base0 _ _ _ _ _).symm
  | n + 1, c => by
    show (tadd n (W n (modT 5 n c)) (W n (modT 5 n (c + 1))),
      tadd n (W n (modT 5 n c)) (tsc a2 n (W n (modT 5 n (c + 1))))) = _
    rw [W_modT n c, W_modT n (c + 1), tadd_tab, tsc_tab, tadd_tab]
    show _ = (tabOf n (fun t => gZ c (mulR (G t) gp)), tabOf n (fun t => gZ c (mulR (G t) gm)))
    rw [tabOf_congr n (fun t => zadd (gZ c (G t)) (gZ (c + 1) (G t))) (fun t => gZ c (mulR (G t) gp))
        (fun t => by rw [gZ_succ]; exact K1 _ _ _ _ _ _),
      tabOf_congr n (fun t => zadd (gZ c (G t)) (zmul a2 (gZ (c + 1) (G t)))) (fun t => gZ c (mulR (G t) gm))
        (fun t => by rw [gZ_succ]; exact K2 _ _ _ _ _ _)]

def sumN (h : List Bool → Nat) : List (List Bool) → Nat
  | [] => 0
  | x :: L => h x + sumN h L

theorem sumN_app (h : List Bool → Nat) : ∀ A B, sumN h (A ++ B) = sumN h A + sumN h B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by
    show h x + sumN h (A ++ B) = h x + sumN h A + sumN h B
    rw [sumN_app h A B]; lib_nat

theorem sumN_map (h : List Bool → Nat) (f : List Bool → List Bool) : ∀ L, sumN h (L.map f) = sumN (fun x => h (f x)) L
  | [] => rfl
  | x :: L => by
    show h (f x) + sumN h (L.map f) = h (f x) + sumN _ L
    rw [sumN_map h f L]

theorem nz_tab : ∀ (n : Nat) (f : List Bool → FZ), Found.Pnp2466.nz n (tabOf n f) = sumN (fun t => nzb (f t)) (AllB n)
  | 0, _ => (Nat.add_zero _).symm
  | n + 1, f => by
    show Found.Pnp2466.nz n (tabOf n _) + Found.Pnp2466.nz n (tabOf n _) = sumN _ ((AllB n).map (fun x => false :: x) ++ (AllB n).map (fun x => true :: x))
    rw [nz_tab n, nz_tab n, sumN_app, sumN_map, sumN_map]

def tot (v : R5) : FZ := F5 a1 a1 a1 a1 a1 v

theorem tot_gm (v : R5) : tot (mulR v gm) = a0 := by
  cases v with
  | mk u0 u1 u2 u3 u4 => cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

theorem tot_gp (v : R5) (h : tot v = a0) : tot (mulR v gp) = a0 := by
  have e : tot (mulR v gp) = zmul a2 (tot v) := by
    cases v with
    | mk u0 u1 u2 u3 u4 => cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl
  rw [e, h]; rfl

def allF : List Bool → Bool
  | [] => true
  | true :: _ => false
  | false :: t => allF t

theorem tot_G : ∀ t : List Bool, allF t = false → tot (G t) = a0
  | [], h => absurd h (fun h' => Bool.noConfusion h')
  | true :: t, _ => tot_gm (G t)
  | false :: t, h => tot_gp (G t) (tot_G t h)

theorem entry_nz (v : R5) (h : tot v = a0) : nzb (gZ 0 v) = nzb (cv (L v)) := by
  have e : zadd (gZ 0 v) (cv (L v)) = a0 := by
    have e2 : zadd (gZ 0 v) (cv (L v)) = tot v := by
      cases v with
      | mk u0 u1 u2 u3 u4 => cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl
    rw [e2, h]
  generalize gZ 0 v = x at e
  generalize cv (L v) = y at e
  cases x <;> cases y <;> first | rfl | cases e

theorem ent (b : Bool) (y : LibAccWin5.Z3) : cond (LibAccWin5.nz y) 1 0 ≤ nzb (cv y) + cond b 1 0 := by
  cases y <;> cases b <;> decide

theorem cnt_le (h : List Bool → Nat) (q : List Bool → Bool) (hq : ∀ x, cond (q x) 1 0 ≤ h x) :
    ∀ L, cntL q L ≤ sumN h L
  | [] => Nat.le_refl 0
  | x :: L => by
    show cond (q x) (cntL q L + 1) (cntL q L) ≤ h x + sumN h L
    have r := cnt_le h q hq L
    have hx := hq x
    cases e : q x
    · rw [e] at hx; exact Nat.le_trans r (Nat.le_add_left _ _)
    · rw [e] at hx
      show cntL q L + 1 ≤ h x + sumN h L
      rw [Nat.add_comm (h x)]
      exact Nat.add_le_add r hx

theorem one_allF : ∀ n, sumN (fun t => cond (allF t) 1 0) (AllB n) = 1
  | 0 => rfl
  | n + 1 => by
    show sumN _ ((AllB n).map (fun x => false :: x) ++ (AllB n).map (fun x => true :: x)) = 1
    rw [sumN_app, sumN_map, sumN_map]
    show sumN (fun t => cond (allF t) 1 0) (AllB n) + sumN (fun _ => 0) (AllB n) = 1
    rw [one_allF n]
    have z : ∀ L : List (List Bool), sumN (fun _ => 0) L = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons _ L ih => show 0 + sumN _ L = 0; rw [ih]
    rw [z]

theorem sumN_add (f g : List Bool → Nat) : ∀ L, sumN (fun t => f t + g t) L = sumN f L + sumN g L
  | [] => rfl
  | x :: L => by
    show f x + g x + sumN _ L = f x + sumN f L + (g x + sumN g L)
    rw [sumN_add f g L]; lib_nat

/-- **nz n (W n (modT 5 n 0)) + 1 ≥ nzc n.** -/
theorem nz_ge (n : Nat) : nzc n ≤ Found.Pnp2466.nz n (W n (modT 5 n 0)) + 1 := by
  rw [W_modT, nz_tab, ← one_allF n, ← sumN_add]
  apply cnt_le
  intro t
  show cond (LibAccWin5.nz (L (sumR ((allX t).map (term t))))) 1 0 ≤ nzb (gZ 0 (G t)) + cond (allF t) 1 0
  rw [sumR_term]
  cases hb : allF t
  · rw [entry_nz _ (tot_G t hb)]; exact ent false _
  · exact Nat.le_trans (ent true (L (G t))) (Nat.add_le_add_right (Nat.le_refl _) _) |> fun h => by
      cases e : LibAccWin5.nz (L (G t)) <;> (show _ ≤ _ + 1; first | exact Nat.zero_le _ | exact Nat.le_add_left 1 _)

/-- **Size bound: a MOD_6 ∘ MOD_2 formula for MOD_5 (as a square of s characters equal to the MOD_5 table) has
  C(n, b + i) ≤ s^2 + 1 for some i ∈ {1, 2, 3, 4}, where n = a + b + 4.** -/
theorem mod5_gates (a b : Nat) (Ls : List (Prod FZ (Nat → Bool)))
    (h : tmul (a + b + 4) (sumChi (a + b + 4) Ls) (sumChi (a + b + 4) Ls) = modT 5 (a + b + 4) 0) :
    ch (a + b + 4) (b + 1) ≤ Ls.length * Ls.length + 1 ∨ ch (a + b + 4) (b + 1 + 1) ≤ Ls.length * Ls.length + 1
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ Ls.length * Ls.length + 1
      ∨ ch (a + b + 4) (b + 3 + 1) ≤ Ls.length * Ls.length + 1 := by
  have k : nzc (a + b + 4) ≤ Ls.length * Ls.length + 1 :=
    Nat.le_trans (nz_ge _) (Nat.add_le_add_right (mod_sq 5 (a + b + 4) 0 Ls h) 1)
  match nz_count a b with
  | Or.inl r => exact Or.inl (Nat.le_trans r k)
  | Or.inr (Or.inl r) => exact Or.inr (Or.inl (Nat.le_trans r k))
  | Or.inr (Or.inr (Or.inl r)) => exact Or.inr (Or.inr (Or.inl (Nat.le_trans r k)))
  | Or.inr (Or.inr (Or.inr r)) => exact Or.inr (Or.inr (Or.inr (Nat.le_trans r k)))

end LibAccModTBridge

#print axioms LibAccModTBridge.tabOf_congr
#print axioms LibAccModTBridge.tadd_tab
#print axioms LibAccModTBridge.tsc_tab
#print axioms LibAccModTBridge.cv_add
#print axioms LibAccModTBridge.cv_mul2
#print axioms LibAccModTBridge.shuf
#print axioms LibAccModTBridge.rot5
#print axioms LibAccModTBridge.sc5
#print axioms LibAccModTBridge.mul_gp
#print axioms LibAccModTBridge.mul_gm
#print axioms LibAccModTBridge.K1
#print axioms LibAccModTBridge.K2
#print axioms LibAccModTBridge.mb5
#print axioms LibAccModTBridge.gZ_succ
#print axioms LibAccModTBridge.base0
#print axioms LibAccModTBridge.W_modT
#print axioms LibAccModTBridge.sumN_app
#print axioms LibAccModTBridge.sumN_map
#print axioms LibAccModTBridge.nz_tab
#print axioms LibAccModTBridge.tot_gm
#print axioms LibAccModTBridge.tot_gp
#print axioms LibAccModTBridge.tot_G
#print axioms LibAccModTBridge.entry_nz
#print axioms LibAccModTBridge.ent
#print axioms LibAccModTBridge.cnt_le
#print axioms LibAccModTBridge.one_allF
#print axioms LibAccModTBridge.sumN_add
#print axioms LibAccModTBridge.nz_ge
#print axioms LibAccModTBridge.mod5_gates
