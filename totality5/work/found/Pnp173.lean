/-
  T330 piece 173. found/Pnp173 -- the relevant formulas of a refutation and the lower bound
  form with the variable code (proof complexity ladder, step 3: bounded-depth Frege).

  subs A lists the subformula occurrences of A (subsL for lists). It contains A (subs_self), is
  transitive (subs_trans), and its members have depth <= depth A (subs_depth). For a Tait
  refutation d of the pigeonhole sequents with the code var N, RLd N d is the subformula list of
  need d together with the lines orL G of the pigeonhole sequents; it is closed under members
  (rl_or, rl_and), and if the formulas of need d have depth <= D (D >= 1) all of it has depth
  <= D. fsz N d is its length (the number of subformula occurrences used at the nodes). With the
  decoder dcV, php_no_refutation becomes php_lower: under a schedule whose union bound holds
  with |RL| = fsz N d at every level, no such refutation exists.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp172

namespace Found.Pnp173

open Found.Pnp65 (var)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (mem_app mem_app_l mem_app_r)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp124 (rng)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp132 (Fm depth depthL TD)
open Found.Pnp135 (pigS holeS phpH mem_phpH)
open Found.Pnp151 (codeM codeA)
open Found.Pnp163 (le_max_l le_max_r)
open Found.Pnp168 (need)
open Found.Pnp171 (php_no_refutation)
open Found.Pnp172 (dcV dcV_rng dcV_var)

mutual
def subs : Fm -> List Fm
  | .lit v b => [Fm.lit v b]
  | .orL l => Fm.orL l :: subsL l
  | .andL l => Fm.andL l :: subsL l
def subsL : List Fm -> List Fm
  | [] => []
  | f :: l => subs f ++ subsL l
end

theorem subs_self : forall A : Fm, A ∈ subs A
  | .lit _ _ => List.Mem.head _
  | .orL _ => List.Mem.head _
  | .andL _ => List.Mem.head _

theorem subsL_of : forall (l : List Fm) (B X : Fm), B ∈ l -> X ∈ subs B -> X ∈ subsL l
  | [], _, _, h, _ => nomatch h
  | f :: l, B, X, h, hX => by
    cases mem_cons_cases h with
    | inl e => rw [e] at hX; exact mem_app_l X (subsL l) (subs f) hX
    | inr h2 => exact mem_app_r X (subsL l) (subs f) (subsL_of l B X h2 hX)

theorem subsL_inv : forall (l : List Fm) (X : Fm), X ∈ subsL l -> Exists fun B => B ∈ l /\ X ∈ subs B
  | [], _, h => nomatch h
  | f :: l, X, h => by
    cases mem_app X (subs f) (subsL l) h with
    | inl a => exact Exists.intro f (And.intro (List.Mem.head _) a)
    | inr b =>
      have ⟨B, hB, hX⟩ := subsL_inv l X b
      exact Exists.intro B (And.intro (List.Mem.tail _ hB) hX)

mutual
theorem subs_trans : forall (A X Y : Fm), X ∈ subs A -> Y ∈ subs X -> Y ∈ subs A
  | .lit v b, X, Y, hX, hY => by
    cases mem_cons_cases hX with
    | inl e => rw [e] at hY; exact hY
    | inr h2 => exact nomatch h2
  | .orL l, X, Y, hX, hY => by
    cases mem_cons_cases hX with
    | inl e => rw [e] at hY; exact hY
    | inr h2 => exact List.Mem.tail _ (subsL_trans l X Y h2 hY)
  | .andL l, X, Y, hX, hY => by
    cases mem_cons_cases hX with
    | inl e => rw [e] at hY; exact hY
    | inr h2 => exact List.Mem.tail _ (subsL_trans l X Y h2 hY)
theorem subsL_trans : forall (l : List Fm) (X Y : Fm), X ∈ subsL l -> Y ∈ subs X -> Y ∈ subsL l
  | [], _, _, h, _ => nomatch h
  | f :: l, X, Y, hX, hY => by
    cases mem_app X (subs f) (subsL l) hX with
    | inl a => exact mem_app_l Y (subsL l) (subs f) (subs_trans f X Y a hY)
    | inr b => exact mem_app_r Y (subsL l) (subs f) (subsL_trans l X Y b hY)
end

mutual
theorem subs_depth : forall (A X : Fm), X ∈ subs A -> depth X <= depth A
  | .lit v b, X, hX => by
    cases mem_cons_cases hX with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr h2 => exact nomatch h2
  | .orL l, X, hX => by
    cases mem_cons_cases hX with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr h2 => exact Nat.le_succ_of_le (subsL_depth l X h2)
  | .andL l, X, hX => by
    cases mem_cons_cases hX with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr h2 => exact Nat.le_succ_of_le (subsL_depth l X h2)
theorem subsL_depth : forall (l : List Fm) (X : Fm), X ∈ subsL l -> depth X <= depthL l
  | [], _, h => nomatch h
  | f :: l, X, hX => by
    cases mem_app X (subs f) (subsL l) hX with
    | inl a => exact Nat.le_trans (subs_depth f X a) (le_max_l _ _)
    | inr b => exact Nat.le_trans (subsL_depth l X b) (le_max_r _ _)
end

/-- A list of roots gives a list closed under members. -/
theorem rl_or (R : List Fm) (l : List Fm) (B : Fm) (h : Fm.orL l ∈ subsL R) (hB : B ∈ l) : B ∈ subsL R := by
  have ⟨A, hA, hX⟩ := subsL_inv R _ h
  exact subsL_of R A B hA (subs_trans A (Fm.orL l) B hX (List.Mem.tail _ (subsL_of l B B hB (subs_self B))))

theorem rl_and (R : List Fm) (l : List Fm) (B : Fm) (h : Fm.andL l ∈ subsL R) (hB : B ∈ l) : B ∈ subsL R := by
  have ⟨A, hA, hX⟩ := subsL_inv R _ h
  exact subsL_of R A B hA (subs_trans A (Fm.andL l) B hX (List.Mem.tail _ (subsL_of l B B hB (subs_self B))))

theorem depthL_lits (b : Bool) (c : Nat -> Nat) : forall Hl : List Nat,
    depthL (mapL (fun j => Fm.lit (c j) b) Hl) = 0
  | [] => rfl
  | j :: Hl => by
    show Nat.max 0 (depthL (mapL (fun j => Fm.lit (c j) b) Hl)) = 0
    rw [depthL_lits b c Hl]
    rfl

theorem php_depth (cd : Nat -> Nat -> Nat) (Pg Hl : List Nat) (G : List Fm) (h : G ∈ phpH cd Pg Hl) :
    depthL G = 0 := by
  cases mem_phpH cd Pg Hl G h with
  | inl a =>
    have ⟨i, _, e⟩ := a
    rw [e]
    exact depthL_lits true (cd i) Hl
  | inr b =>
    have ⟨j, _, i, _, i', _, _, e⟩ := b
    rw [e]
    rfl

section
variable (N : Nat)

def roots (d : TD (phpH (var N) (rng (N + 1)) (rng N)) []) : List Fm :=
  need d ++ mapL (fun G => Fm.orL G) (phpH (var N) (rng (N + 1)) (rng N))

def RLd (d : TD (phpH (var N) (rng (N + 1)) (rng N)) []) : List Fm := subsL (roots N d)

/-- The number of subformula occurrences used at the nodes of d. -/
def fsz (d : TD (phpH (var N) (rng (N + 1)) (rng N)) []) : Nat := (RLd N d).length

theorem rld_depth (D : Nat) (hD1 : 1 <= D) (d : TD (phpH (var N) (rng (N + 1)) (rng N)) [])
    (hd : forall A, A ∈ need d -> depth A <= D) : forall A, A ∈ RLd N d -> depth A <= D := fun A hA => by
  have ⟨R, hR, hA'⟩ := subsL_inv _ A hA
  refine Nat.le_trans (subs_depth R A hA') ?_
  cases mem_app R _ _ hR with
  | inl a => exact hd R a
  | inr b =>
    have ⟨G, hG, e⟩ := mem_mapL_inv _ R _ b
    rw [e]
    show depthL G + 1 <= D
    rw [php_depth _ _ _ G hG]
    exact hD1

theorem php_lower (D K t : Nat) (Ls ms qs : Nat -> Nat) (hD1 : 1 <= D) (hK : 1 <= K)
    (hlm : forall j, j <= D -> Ls j + ms j = N) (hroom : forall j, j <= D -> K + K + K + K <= ms j)
    (hL0 : Ls 0 = 0) (hq : forall j, j < D -> Ls j + qs j = Ls (j + 1) + 1)
    (hD : forall j, j < D -> (ms (j + 1) + 1) * ms (j + 1) <= qs j) (hq1 : forall j, j < D -> 1 <= qs j)
    (hKt : t + t <= K + 1)
    (d : TD (phpH (var N) (rng (N + 1)) (rng N)) []) (hd : forall A, A ∈ need d -> depth A <= D)
    (hsm : forall j, j < D -> fsz N d * ((ms (j + 1) + 1) * (((ms (j + 1) + 1) * ms (j + 1)) ^ t *
      ((codeM K (t + t)).length * (codeA (K + K + (ms (j + 1) + 1 + ms (j + 1))) (t + t)).length))) < qs j ^ t) :
    False :=
  php_no_refutation N D K t Ls ms qs (var N) (dcV N) (fun v i j h => dcV_rng N v i j h)
    (fun i j hi hj => dcV_var N i j hi hj) (RLd N d)
    (fun l B h hB => rl_or _ l B h hB) (fun l B h hB => rl_and _ l B h hB)
    (rld_depth N D hD1 d hd) hK hlm hroom hL0 hq hD hq1 hKt hsm d
    (fun A hA => subsL_of _ A A (mem_app_l A _ _ hA) (subs_self A))
    (fun G hG => subsL_of _ _ _ (mem_app_r _ _ _ (mem_mapL (fun G => Fm.orL G) G _ hG)) (subs_self _))

end

end Found.Pnp173

#print axioms Found.Pnp173.subs_self
#print axioms Found.Pnp173.subsL_of
#print axioms Found.Pnp173.subsL_inv
#print axioms Found.Pnp173.subs_trans
#print axioms Found.Pnp173.subs_depth
#print axioms Found.Pnp173.rl_or
#print axioms Found.Pnp173.rl_and
#print axioms Found.Pnp173.depthL_lits
#print axioms Found.Pnp173.php_depth
#print axioms Found.Pnp173.rld_depth
#print axioms Found.Pnp173.php_lower
#print axioms Found.Pnp173.subsL_trans
#print axioms Found.Pnp173.subsL_depth
