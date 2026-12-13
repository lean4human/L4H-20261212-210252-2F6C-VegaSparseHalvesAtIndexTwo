import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

namespace VegaIndexTwo

theorem selectBipartiteDeletionSide (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 < a + b + c + d) :
    (0 < a ∧ 2 * (a*b + c*d) ≤ (a+b+c+d)*b) ∨
    (0 < b ∧ 2 * (a*b + c*d) ≤ (a+b+c+d)*a) ∨
    (0 < c ∧ 2 * (a*b + c*d) ≤ (a+b+c+d)*d) ∨
    (0 < d ∧ 2 * (a*b + c*d) ≤ (a+b+c+d)*c) := by
  by_contra! bad
  let N := a + b + c + d
  let E := a*b+c*d
  change (0 < a → N*b < 2*E) ∧ (0 < b → N*a < 2*E) ∧
    (0 < c → N*d < 2*E) ∧ (0 < d → N*c < 2*E) at bad
  have sumBudget (u v : ℚ) (uNonneg : 0 ≤ u) (h : 0 < u → N*v < 2*E) :
      u*(N*v) ≤ u*(2*E) := by
    rcases eq_or_lt_of_le uNonneg with zero | positive
    · simp [← zero]
    · exact (mul_lt_mul_of_pos_left (h positive) positive).le
  have A := sumBudget a b ha bad.1
  have B := sumBudget b a hb bad.2.1
  have C := sumBudget c d hc bad.2.2.1
  have D := sumBudget d c hd bad.2.2.2
  have atLeastOne : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d := by
    by_contra! zero
    linarith
  rcases atLeastOne with pa | pb | pc | pd
  · have := mul_lt_mul_of_pos_left (bad.1 pa) pa
    dsimp [N, E] at *
    linarith
  · have := mul_lt_mul_of_pos_left (bad.2.1 pb) pb
    dsimp [N, E] at *
    linarith
  · have := mul_lt_mul_of_pos_left (bad.2.2.1 pc) pc
    dsimp [N, E] at *
    linarith
  · have := mul_lt_mul_of_pos_left (bad.2.2.2 pd) pd
    dsimp [N, E] at *
    linarith


theorem bipartiteFirstDecrement (a b c d : ℕ) (ha : 0 < a)
    (total : 2 ≤ a+b+c+d) (largeDegree : 2*(a*b+c*d) ≤ (a+b+c+d)*b) :
    ((a-1)*b+c*d)*(a+b+c+d) ≤ (a*b+c*d)*(a+b+c+d-2) := by
  have normalized : (2 : ℚ)*((a:ℚ)*b+(c:ℚ)*d) ≤ ((a:ℚ)+b+c+d)*b := by
    exact_mod_cast largeDegree
  have goalAsRational :
      (((a-1 : ℕ):ℚ)*b+(c:ℚ)*d)*((a:ℚ)+b+c+d) ≤
        ((a:ℚ)*b+(c:ℚ)*d)*((a+b+c+d-2 : ℕ):ℚ) := by
    push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub total]
    linarith only [normalized]
  exact_mod_cast goalAsRational

theorem bipartiteSingleDecrement (a b c d : ℕ) (size : 2 ≤ a+b+c+d) :
    ∃ a' b' c' d' : ℕ, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧
      a'+b'+c'+d' = a+b+c+d-1 ∧
      (a'*b'+c'*d')*(a+b+c+d) ≤ (a*b+c*d)*(a+b+c+d-2) := by
  have selection := selectBipartiteDeletionSide (a:ℚ) (b:ℚ) (c:ℚ) (d:ℚ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (show 0 < a+b+c+d by omega))
  have integerChoice :
      (0 < a ∧ 2*(a*b+c*d) ≤ (a+b+c+d)*b) ∨
      (0 < b ∧ 2*(a*b+c*d) ≤ (a+b+c+d)*a) ∨
      (0 < c ∧ 2*(a*b+c*d) ≤ (a+b+c+d)*d) ∨
      (0 < d ∧ 2*(a*b+c*d) ≤ (a+b+c+d)*c) := by
    exact_mod_cast selection
  rcases integerChoice with ⟨pa, h⟩ | ⟨pb, h⟩ | ⟨pc, h⟩ | ⟨pd, h⟩
  · exact ⟨a-1,b,c,d,by omega,le_rfl,le_rfl,le_rfl,by omega,
      bipartiteFirstDecrement a b c d pa size h⟩
  · refine ⟨a,b-1,c,d,le_rfl,by omega,le_rfl,le_rfl,by omega,?_⟩
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using
      bipartiteFirstDecrement b a c d pb (by omega) (by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h)
  · refine ⟨a,b,c-1,d,le_rfl,le_rfl,by omega,le_rfl,by omega,?_⟩
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using
      bipartiteFirstDecrement c d a b pc (by omega) (by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h)
  · refine ⟨a,b,c,d-1,le_rfl,le_rfl,le_rfl,by omega,by omega,?_⟩
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using
      bipartiteFirstDecrement d c a b pd (by omega) (by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h)


theorem selectBipartiteClassSizesCore (total : ℕ) :
    ∀ (a b c d : ℕ), a+b+c+d = total →
      ∀ m : ℕ, 2 ≤ m → m ≤ total →
        ∃ a' b' c' d' : ℕ, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧
          a'+b'+c'+d' = m ∧
          (a'*b'+c'*d') * (total*(total-1)) ≤ (a*b+c*d) * (m*(m-1)) := by
  induction total using Nat.strong_induction_on with
  | h total smaller =>
    intro a b c d totalEq m lower upper
    by_cases same : m = total
    · subst m
      exact ⟨a,b,c,d,le_rfl,le_rfl,le_rfl,le_rfl,totalEq,le_rfl⟩
    have stepAvailable : 2 ≤ a+b+c+d := by omega
    obtain ⟨a₁,b₁,c₁,d₁,ha,hb,hc,hd,stepSize,stepEdges⟩ :=
      bipartiteSingleDecrement a b c d stepAvailable
    rw [totalEq] at stepSize stepEdges
    obtain ⟨a₂,b₂,c₂,d₂,ha₂,hb₂,hc₂,hd₂,finalSize,finalEdges⟩ :=
      smaller (total-1) (by omega) a₁ b₁ c₁ d₁ stepSize m lower (by omega)
    have totalSub : (total-1-1) = total-2 := by omega
    rw [totalSub] at finalEdges
    refine ⟨a₂,b₂,c₂,d₂,ha₂.trans ha,hb₂.trans hb,hc₂.trans hc,hd₂.trans hd,finalSize,?_⟩
    apply Nat.le_of_mul_le_mul_right (c := total - 2) ?_ (by omega)
    calc
      (a₂*b₂+c₂*d₂) * (total*(total-1)) * (total-2) =
        (a₂*b₂+c₂*d₂) * ((total-1)*(total-2)) * total := by ac_rfl
      _ ≤ (a₁*b₁+c₁*d₁) * (m*(m-1)) * total := Nat.mul_le_mul_right total finalEdges
      _ = (a₁*b₁+c₁*d₁) * total * (m*(m-1)) := by ac_rfl
      _ ≤ (a*b+c*d) * (total-2) * (m*(m-1)) := Nat.mul_le_mul_right (m*(m-1)) stepEdges
      _ = (a*b+c*d) * (m*(m-1)) * (total-2) := by ac_rfl


theorem scaleTwoBipartiteEdgeBudget (n m original selected extra : ℕ)
    (minSize : 2 ≤ m) (enough : m ≤ n)
    (originalBound : 8 * original ≤ n^2 + extra^2)
    (relative : selected * (n*(n-1)) ≤ original*(m*(m-1))) :
    8 * selected ≤ m^2 + extra^2 := by
  have qn : 1 ≤ (n:ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
  have qm : 1 ≤ (m:ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
  have qm_le : (m:ℚ) ≤ n := by exact_mod_cast enough
  have qorig : (8:ℚ)*original ≤ (n:ℚ)^2 + (extra:ℚ)^2 := by exact_mod_cast originalBound
  have qrel : (selected:ℚ)*((n:ℚ)*((n:ℚ)-1)) ≤ (original:ℚ)*((m:ℚ)*((m:ℚ)-1)) := by
    have h : (selected:ℚ)*((n:ℚ)*(((n-1:ℕ):ℚ))) ≤
        (original:ℚ)*((m:ℚ)*(((m-1:ℕ):ℚ))) := by exact_mod_cast relative
    simpa [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ m by omega)] using h
  have first : (n:ℚ)^2 * ((m:ℚ)*((m:ℚ)-1)) ≤
      ((n:ℚ)*((n:ℚ)-1))*(m:ℚ)^2 := by
    have main := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℚ) by positivity)
      (show 0 ≤ (m:ℚ) by positivity)) (sub_nonneg.mpr qm_le)
    nlinarith only [main]
  have second : (extra:ℚ)^2 * ((m:ℚ)*((m:ℚ)-1)) ≤
      ((n:ℚ)*((n:ℚ)-1))*(extra:ℚ)^2 := by
    have ratio := mul_le_mul qm_le (sub_le_sub_right qm_le 1) (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left ratio (sq_nonneg (extra:ℚ))).trans_eq (mul_comm ..)
  have adjusted := mul_le_mul_of_nonneg_right qorig
    (show 0 ≤ (m:ℚ)*((m:ℚ)-1) by positivity)
  have relativeScaled := mul_le_mul_of_nonneg_left qrel (by decide : (0:ℚ) ≤ 8)
  have combined : (8*(selected:ℚ))*((n:ℚ)*((n:ℚ)-1)) ≤
      ((m:ℚ)^2+(extra:ℚ)^2)*((n:ℚ)*((n:ℚ)-1)) := by
    linarith only [first, second, adjusted, relativeScaled]
  have positive : 0 < (n:ℚ)*((n:ℚ)-1) := by
    have : (2:ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    exact mul_pos (by linarith) (by linarith)
  exact_mod_cast (le_of_mul_le_mul_right combined positive)


theorem selectTwoBipartiteWidths (a b c d m extra : ℕ) (available : m ≤ a+b+c+d)
    (fullBound : 8*(a*b+c*d) ≤ (a+b+c+d)^2+extra^2) :
    ∃ a' b' c' d' : ℕ, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧
      a'+b'+c'+d'=m ∧ 8*(a'*b'+c'*d') ≤ m^2+extra^2 := by
  rcases m with (_ | m)
  · exact ⟨0,0,0,0,by omega,by omega,by omega,by omega,by simp,by simp⟩
  rcases m with (_ | m)
  · have one : 1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d := by omega
    rcases one with h | h | h | h
    · exact ⟨1,0,0,0,h,by omega,by omega,by omega,by simp,by simp⟩
    · exact ⟨0,1,0,0,by omega,h,by omega,by omega,by simp,by simp⟩
    · exact ⟨0,0,1,0,by omega,by omega,h,by omega,by simp,by simp⟩
    · exact ⟨0,0,0,1,by omega,by omega,by omega,h,by simp,by simp⟩
  · obtain ⟨a',b',c',d',ha,hb,hc,hd,card,relative⟩ :=
      selectBipartiteClassSizesCore (a+b+c+d) a b c d rfl _ (by omega) available
    exact ⟨a',b',c',d',ha,hb,hc,hd,card,
      scaleTwoBipartiteEdgeBudget _ _ _ _ _ (by omega) available fullBound relative⟩


def twoBipartiteCenterEdges (a b c d x y : ℕ) : ℕ :=
  a*b+c*d+x*(a+c)+y*(b+d)+x*y

theorem selectBorderCompletion (a b c d x y m extra : ℕ)
    (available : m ≤ a+b+c+d+x+y)
    (augmentedBound : ∀ x' y' : ℕ,
      8*((a+y')*(b+x')+(c+y')*(d+x')) ≤ (a+b+c+d+2*(x'+y'))^2+extra^2) :
    ∃ a' b' c' d' x' y' : ℕ,
      a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧ x' ≤ x ∧ y' ≤ y ∧
      a'+b'+c'+d'+x'+y'=m ∧
      8*twoBipartiteCenterEdges a' b' c' d' x' y' ≤ (max m (2*m-(a+b+c+d)))^2+extra^2 := by
  by_cases chooseOnlyCycle : m ≤ a+b+c+d
  · have baseBound : 8*(a*b+c*d) ≤ (a+b+c+d)^2+extra^2 := by
      simpa using augmentedBound 0 0
    obtain ⟨a',b',c',d',ha,hb,hc,hd,size,edges⟩ :=
      selectTwoBipartiteWidths a b c d m extra chooseOnlyCycle baseBound
    refine ⟨a',b',c',d',0,0,ha,hb,hc,hd,by omega,by omega,by omega,?_⟩
    rw [max_eq_left (by omega)]
    simpa [twoBipartiteCenterEdges] using edges
  · let x' := min x (m-(a+b+c+d))
    let y' := m-(a+b+c+d)-x'
    have enoughX : x' ≤ x := min_le_left _ _
    have maxX : x' ≤ m-(a+b+c+d) := min_le_right _ _
    have enoughY : y' ≤ y := by
      dsimp [x',y']
      omega
    have size : a+b+c+d+x'+y'=m := by dsimp [y']; omega
    have covers : (a+y')*(b+x')+(c+y')*(d+x') =
        twoBipartiteCenterEdges a b c d x' y' + x'*y' := by
      unfold twoBipartiteCenterEdges
      ring
    have edges := augmentedBound x' y'
    rw [covers] at edges
    have newTotal : a+b+c+d+2*(x'+y') = max m (2*m-(a+b+c+d)) := by omega
    rw [newTotal] at edges
    refine ⟨a,b,c,d,x',y',le_rfl,le_rfl,le_rfl,le_rfl,enoughX,enoughY,size,?_⟩
    apply le_trans _ edges
    calc
      8*twoBipartiteCenterEdges a b c d x' y' ≤
        8*(twoBipartiteCenterEdges a b c d x' y' + x'*y') := by omega


theorem twoBipartitePairingBound (x₁ x₂ y₁ y₂ : ℚ)
    (xOrder : x₂ ≤ x₁) (yOrder : y₁ ≤ y₂) :
    8 * (x₁ * y₁ + x₂ * y₂) ≤ (x₁ + x₂ + y₁ + y₂) ^ 2 := by
  have pair_order := mul_nonneg (sub_nonneg.mpr xOrder) (sub_nonneg.mpr yOrder)
  have side_sizes := sq_nonneg (x₁ + x₂ - y₁ - y₂)
  nlinarith

theorem twoBipartiteOrderBound (x₁ x₂ y₁ y₂ : ℚ) :
    8 * (x₁ * y₁ + x₂ * y₂) ≤
      (x₁ + x₂ + y₁ + y₂) ^ 2 + (x₁ + y₁ - (x₂ + y₂)) ^ 2 := by
  nlinarith [sq_nonneg (x₁ - y₁), sq_nonneg (x₂ - y₂)]

theorem vegaBorderThreshold (n used imbalance edges : ℚ)
    (nNonneg : 0 ≤ n) (usedNonneg : 0 ≤ used) (imbalanceNonneg : 0 ≤ imbalance)
    (usedBound : used ≤ 19 * n / 48) (imbalanceBound : imbalance ≤ n / 18)
    (edgeBound : 8 * edges ≤ used ^ 2 + imbalance ^ 2) :
    50 * edges ≤ n ^ 2 := by
  have usedSquare := mul_nonneg (sub_nonneg.mpr usedBound)
    (show 0 ≤ 19 * n / 48 + used by linarith)
  have imbalanceSquare := mul_nonneg (sub_nonneg.mpr imbalanceBound)
    (show 0 ≤ n / 18 + imbalance by linarith)
  nlinarith

theorem vegaOrderedBorderThreshold (n used edges : ℚ)
    (nNonneg : 0 ≤ n) (usedNonneg : 0 ≤ used) (usedBound : used ≤ 2 * n / 5)
    (edgeBound : 8 * edges ≤ used ^ 2) : 50 * edges ≤ n ^ 2 := by
  have usedSquare := mul_nonneg (sub_nonneg.mpr usedBound)
    (show 0 ≤ 2 * n / 5 + used by linarith)
  nlinarith


theorem vegaWeightedBorderSelection (n a b c d x y m slack : ℕ)
    (available : m ≤ a+b+c+d+x+y)
    (threshold :
      (c ≤ a ∧ b ≤ d ∧ 5 * max m (2*m-(a+b+c+d)) ≤ 2*n) ∨
      ((a:ℚ)+b-((c:ℚ)+d) ≤ slack ∧ (c:ℚ)+d-((a:ℚ)+b) ≤ slack ∧
        48 * max m (2*m-(a+b+c+d)) ≤ 19*n ∧ 18*slack ≤ n)) :
    ∃ a' b' c' d' x' y' : ℕ,
      a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧ x' ≤ x ∧ y' ≤ y ∧
      a'+b'+c'+d'+x'+y'=m ∧
      50*twoBipartiteCenterEdges a' b' c' d' x' y' ≤ n^2 := by
  let used := max m (2*m-(a+b+c+d))
  rcases threshold with ⟨xOrder, yOrder, bound⟩ | ⟨high, low, bound, slackBound⟩
  · have edgeBudget (u v : ℕ) :
        8*((a+v)*(b+u)+(c+v)*(d+u)) ≤ (a+b+c+d+2*(u+v))^2+0^2 := by
      have left : (c:ℚ)+v ≤ (a:ℚ)+v := add_le_add_left (show (c:ℚ) ≤ a by exact_mod_cast xOrder) _
      have right : (b:ℚ)+u ≤ (d:ℚ)+u := add_le_add_left (show (b:ℚ) ≤ d by exact_mod_cast yOrder) _
      have raw := twoBipartitePairingBound ((a:ℚ)+v) ((c:ℚ)+v) ((b:ℚ)+u) ((d:ℚ)+u) left right
      have same : ((a:ℚ)+v)+((c:ℚ)+v)+((b:ℚ)+u)+((d:ℚ)+u) =
          (a:ℚ)+b+c+d+2*((u:ℚ)+v) := by ring
      rw [same] at raw
      simpa using (show 8*((a+v)*(b+u)+(c+v)*(d+u)) ≤ (a+b+c+d+2*(u+v))^2 by
        exact_mod_cast raw)
    obtain ⟨ap,bp,cp,dp,xp,yp,ha,hb,hc,hd,hx,hy,size,edges⟩ :=
      selectBorderCompletion a b c d x y m 0 available edgeBudget
    refine ⟨ap,bp,cp,dp,xp,yp,ha,hb,hc,hd,hx,hy,size,?_⟩
    have qcap : (5:ℚ)*used ≤ 2*(n:ℚ) := by exact_mod_cast bound
    have qedges : (8:ℚ)*twoBipartiteCenterEdges ap bp cp dp xp yp ≤ (used:ℚ)^2 := by
      exact_mod_cast (show 8*twoBipartiteCenterEdges ap bp cp dp xp yp ≤ used^2 by simpa [used] using edges)
    exact_mod_cast vegaOrderedBorderThreshold (n:ℚ) (used:ℚ) (twoBipartiteCenterEdges ap bp cp dp xp yp:ℚ)
      (by positivity) (by positivity) (by linarith) qedges
  · have edgeBudget (u v : ℕ) :
        8*((a+v)*(b+u)+(c+v)*(d+u)) ≤ (a+b+c+d+2*(u+v))^2+slack^2 := by
      have raw := twoBipartiteOrderBound ((a:ℚ)+v) ((c:ℚ)+v) ((b:ℚ)+u) ((d:ℚ)+u)
      have same : ((a:ℚ)+v)+((c:ℚ)+v)+((b:ℚ)+u)+((d:ℚ)+u) =
          (a:ℚ)+b+c+d+2*((u:ℚ)+v) := by ring
      have difference : ((a:ℚ)+v+((b:ℚ)+u))-((c:ℚ)+v+((d:ℚ)+u)) =
          (a:ℚ)+b-((c:ℚ)+d) := by ring
      rw [same, difference] at raw
      have square := mul_nonneg (show 0 ≤ (slack:ℚ)-((a:ℚ)+b-((c:ℚ)+d)) by linarith)
        (show 0 ≤ (slack:ℚ)+((a:ℚ)+b-((c:ℚ)+d)) by linarith)
      have q :
          (8:ℚ)*(((a:ℚ)+v)*((b:ℚ)+u)+((c:ℚ)+v)*((d:ℚ)+u)) ≤
            ((a:ℚ)+b+c+d+2*((u:ℚ)+v))^2+(slack:ℚ)^2 := by linarith only [raw, square]
      exact_mod_cast q
    obtain ⟨ap,bp,cp,dp,xp,yp,ha,hb,hc,hd,hx,hy,size,edges⟩ :=
      selectBorderCompletion a b c d x y m slack available edgeBudget
    refine ⟨ap,bp,cp,dp,xp,yp,ha,hb,hc,hd,hx,hy,size,?_⟩
    have qcap : (48:ℚ)*used ≤ 19*(n:ℚ) := by exact_mod_cast bound
    have qslack : (18:ℚ)*slack ≤ n := by exact_mod_cast slackBound
    have qedges : (8:ℚ)*twoBipartiteCenterEdges ap bp cp dp xp yp ≤ (used:ℚ)^2+(slack:ℚ)^2 := by
      exact_mod_cast (show 8*twoBipartiteCenterEdges ap bp cp dp xp yp ≤ used^2+slack^2 by simpa [used] using edges)
    exact_mod_cast vegaBorderThreshold (n:ℚ) (used:ℚ) (slack:ℚ)
      (twoBipartiteCenterEdges ap bp cp dp xp yp:ℚ)
      (by positivity) (by positivity) (by positivity) (by linarith) (by linarith) qedges



open scoped BigOperators

theorem blowupEdgeCountByFibers {V I : Type} [Fintype V] [Fintype I]
    [DecidableEq I] (G : SimpleGraph V) (B : SimpleGraph I) [DecidableRel B.Adj]
    (f : V → I) (adjacency : ∀ u v, G.Adj u v ↔ B.Adj (f u) (f v)) :
    2 * G.edgeSet.ncard =
      ∑ i : I, (Finset.univ.filter (fun v => f v = i)).card *
        ∑ j ∈ Finset.univ.filter (B.Adj i), (Finset.univ.filter (fun v => f v = j)).card := by
  classical
  let w (i : I) := (Finset.univ.filter fun v => f v = i).card
  let d (i : I) := ∑ j ∈ Finset.univ.filter (B.Adj i), w j
  have deg (u : V) : G.degree u = d (f u) := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    dsimp [d, w]
    rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      (Finset.univ.filter (B.Adj (f u))) f]
    congr 1
    ext v
    simp [adjacency]
  change 2 * G.edgeSet.ncard = ∑ i, w i * d i
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v, G.degree v = ∑ v, d (f v) := Finset.sum_congr rfl fun v _ => deg v
    _ = ∑ i : I, ∑ v ∈ Finset.univ.filter (fun v => f v = i), d (f v) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro v _
      exact Finset.mem_univ _
    _ = ∑ i : I, w i * d i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_const_nat
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]

theorem existsFinsetWithFiberCounts {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    (f : V → I) (wanted : I → ℕ)
    (available : ∀ i, wanted i ≤ (Finset.univ.filter fun v => f v = i).card) :
    ∃ S : Finset V, ∀ i, (S.filter fun v => f v = i).card = wanted i := by
  classical
  have each (i : I) := Finset.exists_subset_card_eq (available i)
  choose part included size using each
  refine ⟨Finset.univ.biUnion part, fun i => ?_⟩
  have separated : (Finset.univ.biUnion part).filter (fun v => f v = i) = part i := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, inPart⟩, atIndex⟩
      have atPart := (Finset.mem_filter.mp (included j inPart)).2
      rwa [← atIndex, atPart]
    · intro inPart
      exact ⟨⟨i, inPart⟩, (Finset.mem_filter.mp (included i inPart)).2⟩
  rw [separated, size]


theorem sparseHalfFromWeightedBlowup {n : ℕ} {I : Type} [Fintype I]
    [DecidableEq I] (G : SimpleGraph (Fin n)) (B : SimpleGraph I) [DecidableRel B.Adj]
    (f : Fin n → I) (adjacency : ∀ u v, G.Adj u v ↔ B.Adj (f u) (f v))
    (w : I → ℕ)
    (available : ∀ i, w i ≤ (Finset.univ.filter fun v => f v = i).card)
    (half : ∑ i, w i = n / 2)
    (sparse : 50 * (∑ i : I, w i * ∑ j ∈ Finset.univ.filter (B.Adj i), w j) ≤ 2 * n ^ 2) :
    ∃ S : Finset (Fin n), S.card = n / 2 ∧
      50 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard ≤ n ^ 2 := by
  classical
  obtain ⟨S, counts⟩ := existsFinsetWithFiberCounts f w available
  have size : S.card = n / 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := f) (by simp), ← half]
    exact Finset.sum_congr rfl fun i _ => counts i
  refine ⟨S, size, ?_⟩
  let fS (v : (↑S : Set (Fin n))) : I := f v.val
  have inducedCounts (i : I) :
      (Finset.univ.filter fun v => fS v = i).card = w i := by
    rw [← counts i, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ (↑S : Set (Fin n))))]
    congr 1
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, fS]
    constructor
    · rintro ⟨a, h, rfl⟩
      exact ⟨a.property, h⟩
    · rintro ⟨inS, h⟩
      exact ⟨⟨v, inS⟩, h, rfl⟩
  have doubleEdges := blowupEdgeCountByFibers (G.induce (↑S : Set (Fin n))) B fS
    (fun u v => adjacency u.val v.val)
  simp_rw [inducedCounts] at doubleEdges
  rw [← doubleEdges] at sparse
  omega

theorem pentagonCompletionBound (n t small missing : ℕ)
    (largePair : 2*n ≤ 5*t) (smallerSide : 2*small ≤ t)
    (missingBound : 2*missing+2*t ≤ n) :
    50*small*missing ≤ n^2 := by
  have ht : (2:ℚ)*(n:ℚ)/5 ≤ t := by
    have h : (2:ℚ)*(n:ℚ) ≤ 5*(t:ℚ) := by exact_mod_cast largePair
    linarith
  have hs : (small:ℚ) ≤ (t:ℚ)/2 := by
    have h : (2:ℚ)*(small:ℚ) ≤ t := by exact_mod_cast smallerSide
    linarith
  have hm : (missing:ℚ) ≤ (n:ℚ)/2-(t:ℚ) := by
    have h : (2:ℚ)*(missing:ℚ)+2*(t:ℚ) ≤ n := by exact_mod_cast missingBound
    linarith
  have nonnegMissing : (0:ℚ) ≤ missing := Nat.cast_nonneg _
  have nonnegT : (0:ℚ) ≤ t := Nat.cast_nonneg _
  have bound := mul_le_mul hs hm nonnegMissing (show 0 ≤ (t:ℚ)/2 by linarith)
  have decreasing := mul_nonneg
    (show 0 ≤ (t:ℚ)-2*(n:ℚ)/5 by linarith)
    (show 0 ≤ (t:ℚ)+2*(n:ℚ)/5-(n:ℚ)/2 by
      have : 0 ≤ (n:ℚ) := by positivity
      linarith)
  have q : (50:ℚ)*(small:ℚ)*(missing:ℚ) ≤ (n:ℚ)^2 := by
    nlinarith only [bound, decreasing]
  exact_mod_cast q

theorem pentagonSelectFromLargeIndependentPair (a c b d e : ℕ)
    (largePair : 2*(a+c+b+d+e) ≤ 5*(a+b))
    (oppositeD : c+e ≤ a+b) (oppositeE : c+d ≤ a+b) :
    ∃ a' c' b' d' e' : ℕ, a' ≤ a ∧ c' ≤ c ∧ b' ≤ b ∧ d' ≤ d ∧ e' ≤ e ∧
      a'+c'+b'+d'+e'=(a+c+b+d+e)/2 ∧
      50*(a'*c'+c'*b'+b'*d'+d'*e'+e'*a') ≤ (a+c+b+d+e)^2 := by
  let n := a+c+b+d+e
  let half := n/2
  by_cases independent : half ≤ a+b
  · let a' := min a half
    let b' := half-a'
    have hb' : b' ≤ b := by dsimp [a',b']; omega
    have hm : a'+b'=half := by have := min_le_right a half; dsimp [a',b']; omega
    exact ⟨a',0,b',0,0,min_le_left _ _,Nat.zero_le _,hb',Nat.zero_le _,Nat.zero_le _,
      by simpa [n,half] using hm,by simp⟩
  · let m := half-(a+b)
    have amount : a+b+m=half := by dsimp [m]; omega
    have budget : 2*m+2*(a+b) ≤ n := by dsimp [m,half]; omega
    by_cases order : a ≤ b
    · have cap : m ≤ e := by dsimp [n] at budget; omega
      have edges := pentagonCompletionBound n (a+b) a m largePair (by omega) budget
      exact ⟨a,0,b,0,m,le_rfl,Nat.zero_le _,le_rfl,Nat.zero_le _,cap,
        by simpa [n,half] using amount,by simpa [n,mul_assoc,mul_comm,mul_left_comm] using edges⟩
    · have cap : m ≤ d := by dsimp [n] at budget; omega
      have edges := pentagonCompletionBound n (a+b) b m largePair (by omega) budget
      exact ⟨a,0,b,m,0,le_rfl,Nat.zero_le _,le_rfl,cap,Nat.zero_le _,
        by simpa [n,half] using amount,by simpa [n,mul_assoc] using edges⟩



theorem weightedPentagonSparseHalf (a b c d e : ℕ) :
    ∃ a' b' c' d' e' : ℕ, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧ e' ≤ e ∧
      a'+b'+c'+d'+e'=(a+b+c+d+e)/2 ∧
      50*(a'*b'+b'*c'+c'*d'+d'*e'+e'*a') ≤ (a+b+c+d+e)^2 := by
  let pairSize : Fin 5 → ℕ := ![a+c,b+d,c+e,d+a,e+b]
  obtain ⟨i, _, best⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) pairSize
    Finset.univ_nonempty
  have h0 := best 0 (Finset.mem_univ _)
  have h1 := best 1 (Finset.mem_univ _)
  have h2 := best 2 (Finset.mem_univ _)
  have h3 := best 3 (Finset.mem_univ _)
  have h4 := best 4 (Finset.mem_univ _)
  fin_cases i
  · simp [pairSize] at h0 h1 h2 h3 h4
    obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,size,edges⟩ :=
      pentagonSelectFromLargeIndependentPair a b c d e (by omega) (by omega) (by omega)
    refine ⟨p,q,r,s,t,hp,hq,hr,hs,ht,by omega,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using edges
  · simp [pairSize] at h0 h1 h2 h3 h4
    obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,size,edges⟩ :=
      pentagonSelectFromLargeIndependentPair b c d e a (by omega) (by omega) (by omega)
    refine ⟨t,p,q,r,s,ht,hp,hq,hr,hs,by omega,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using edges
  · simp [pairSize] at h0 h1 h2 h3 h4
    obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,size,edges⟩ :=
      pentagonSelectFromLargeIndependentPair c d e a b (by omega) (by omega) (by omega)
    refine ⟨s,t,p,q,r,hs,ht,hp,hq,hr,by omega,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using edges
  · simp [pairSize] at h0 h1 h2 h3 h4
    obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,size,edges⟩ :=
      pentagonSelectFromLargeIndependentPair d e a b c (by omega) (by omega) (by omega)
    refine ⟨r,s,t,p,q,hr,hs,ht,hp,hq,by omega,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using edges
  · simp [pairSize] at h0 h1 h2 h3 h4
    obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,size,edges⟩ :=
      pentagonSelectFromLargeIndependentPair e a b c d (by omega) (by omega) (by omega)
    refine ⟨q,r,s,t,p,hq,hr,hs,ht,hp,by omega,?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using edges



theorem chooseFiveCapacities (a b c d e m : ℕ) (available : m ≤ a+b+c+d+e) :
    ∃ A B C D E : ℕ, A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ D ≤ d ∧ E ≤ e ∧ A+B+C+D+E=m := by
  let A := min a m
  let B := min b (m-A)
  let C := min c (m-A-B)
  let D := min d (m-A-B-C)
  let E := m-A-B-C-D
  have hAa : A ≤ a := min_le_left _ _
  have hAm : A ≤ m := min_le_right _ _
  have hBb : B ≤ b := min_le_left _ _
  have hBm : B ≤ m-A := min_le_right _ _
  have hCc : C ≤ c := min_le_left _ _
  have hCm : C ≤ m-A-B := min_le_right _ _
  have hDd : D ≤ d := min_le_left _ _
  have hDm : D ≤ m-A-B-C := min_le_right _ _
  have restA : m-A ≤ b+c+d+e := by dsimp only [A]; omega
  have restB : m-A-B ≤ c+d+e := by dsimp only [B]; omega
  have restC : m-A-B-C ≤ d+e := by dsimp only [C]; omega
  have restD : m-A-B-C-D ≤ e := by dsimp only [D]; omega
  exact ⟨A,B,C,D,E,hAa,hBb,hCc,hDd,restD,by dsimp only [E]; omega⟩

theorem smallBorderQuadraticBudget (n m internalEdges crossEdges : ℕ)
    (inner : 50*internalEdges ≤ 4*m^2)
    (cross : 48*crossEdges+48*m^2 ≤ 13*n*m) :
    50*(internalEdges+crossEdges) ≤ n^2 := by
  have ih : (50:ℚ)*internalEdges ≤ 4*(m:ℚ)^2 := by exact_mod_cast inner
  have ch : (48:ℚ)*crossEdges+48*(m:ℚ)^2 ≤ 13*(n:ℚ)*(m:ℚ) := by exact_mod_cast cross
  have sq := sq_nonneg (442*(m:ℚ) - 65*(n:ℚ))
  have sign := sq_nonneg (n:ℚ)
  have q : (50:ℚ)*((internalEdges:ℚ)+crossEdges) ≤ (n:ℚ)^2 := by
    nlinarith only [ih,ch,sq,sign]
  exact_mod_cast q

end VegaIndexTwo
