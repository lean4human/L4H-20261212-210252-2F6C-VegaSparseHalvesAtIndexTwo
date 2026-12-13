import Target
import WeightedSelection

namespace VegaIndexTwo

def indexTwoVertices : Fin 13 → VegaVertex 2 :=
  ![.red 0, .red 1, .blue 0, .blue 1, .green 0, .cycleX .red, .cycleX .blue,
    .cycleX .green, .cycleY .red, .cycleY .blue, .cycleY .green, .apexX, .apexY]

theorem indexTwoVerticesSurj : Function.Surjective indexTwoVertices := by
  intro v
  cases v with
  | red i => fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  | blue i => fin_cases i <;> first | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  | green i => fin_cases i; exact ⟨4, rfl⟩
  | cycleX c => cases c; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩
  | cycleY c => cases c; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩; exact ⟨10, rfl⟩
  | apexX => exact ⟨11, rfl⟩
  | apexY => exact ⟨12, rfl⟩

instance instDecidableVegaAllowed (dY dR : Bool) {i : ℕ} (v : VegaVertex i) :
    Decidable (VegaAllowed dY dR v) := by
  cases v <;> unfold VegaAllowed <;> infer_instance

instance instDecidableVegaForward {i : ℕ} (a b : VegaVertex i) :
    Decidable (VegaForward a b) := by
  cases a <;> cases b <;> unfold VegaForward <;> infer_instance

instance instDecidableVegaAdj (dY dR : Bool) {i : ℕ} (a b : VegaVertex i) :
    Decidable (VegaAdj dY dR a b) := by
  unfold VegaAdj
  infer_instance

noncomputable def indexTwoVerticesEquiv : Fin 13 ≃ VegaVertex 2 :=
  Equiv.ofBijective indexTwoVertices ⟨by decide, indexTwoVerticesSurj⟩

def indexTwoGraph : SimpleGraph (Fin 13) where
  Adj i j := VegaAdj false false (indexTwoVertices i) (indexTwoVertices j)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance indexTwoGraphDecidable : DecidableRel indexTwoGraph.Adj :=
  fun i j => instDecidableVegaAdj false false (indexTwoVertices i) (indexTwoVertices j)

def indexTwoWeightedDegree (weights : Fin 13 → ℕ) (i : Fin 13) : ℕ :=
  ∑ j ∈ Finset.univ.filter (indexTwoGraph.Adj i), weights j

def indexTwoWeightedDoubleEdges (weights : Fin 13 → ℕ) : ℕ :=
  ∑ i, weights i * indexTwoWeightedDegree weights i

theorem indexTwoAllExceptApexY (i : Fin 13) :
    VegaAllowed true false (indexTwoVertices i) ↔ i ≠ 12 := by
  exact (by decide : ∀ j : Fin 13, VegaAllowed true false (indexTwoVertices j) ↔ j ≠ 12) i

theorem weightedDegree0 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 0 = w 2 + w 3 + w 5 + w 8 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 0) = ({2,3,5,8} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree1 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 1 = w 3 + w 4 + w 5 + w 8 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 1) = ({3,4,5,8} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree2 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 2 = w 0 + w 4 + w 6 + w 9 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 2) = ({0,4,6,9} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree3 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 3 = w 0 + w 1 + w 6 + w 9 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 3) = ({0,1,6,9} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree4 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 4 = w 1 + w 2 + w 7 + w 10 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 4) = ({1,2,7,10} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree5 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 5 = w 0 + w 1 + w 9 + w 10 + w 11 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 5) = ({0,1,9,10,11} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree6 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 6 = w 2 + w 3 + w 8 + w 10 + w 11 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 6) = ({2,3,8,10,11} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree7 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 7 = w 4 + w 8 + w 9 + w 11 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 7) = ({4,8,9,11} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree8 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 8 = w 0 + w 1 + w 6 + w 7 + w 12 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 8) = ({0,1,6,7,12} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree9 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 9 = w 2 + w 3 + w 5 + w 7 + w 12 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 9) = ({2,3,5,7,12} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree10 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 10 = w 4 + w 5 + w 6 + w 12 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 10) = ({4,5,6,12} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree11 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 11 = w 5 + w 6 + w 7 + w 12 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 11) = ({5,6,7,12} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

theorem weightedDegree12 (w : Fin 13 → ℕ) : indexTwoWeightedDegree w 12 = w 8 + w 9 + w 10 + w 11 := by
  have row : Finset.univ.filter (indexTwoGraph.Adj 12) = ({8,9,10,11} : Finset (Fin 13)) := by decide
  unfold indexTwoWeightedDegree
  rw [row]
  simp [Nat.add_assoc]

def indexTwoRedSelection (w : Fin 13 → ℕ) (a b c d x y : ℕ) :
    Fin 13 → ℕ := ![w 0,w 1,0,0,0,0,a,c,0,d,b,x,y]

theorem indexTwoRedSelectionEdges (w : Fin 13 → ℕ) (a b c d x y : ℕ) :
    indexTwoWeightedDoubleEdges (indexTwoRedSelection w a b c d x y) =
      2 * twoBipartiteCenterEdges a b c d x y := by
  unfold indexTwoWeightedDoubleEdges
  simp [Fin.sum_univ_succ, weightedDegree0, weightedDegree1, weightedDegree6,
    weightedDegree7, weightedDegree9, weightedDegree10, weightedDegree11, weightedDegree12,
    indexTwoRedSelection, twoBipartiteCenterEdges]
  ring

theorem weightedRedSelection {n m slack : ℕ} (weights : Fin 13 → ℕ)
    (total : n / 2 = weights 0 + weights 1 + m)
    (available : m ≤ weights 6+weights 10+weights 7+weights 9+weights 11+weights 12)
    (threshold :
      (weights 7 ≤ weights 6 ∧ weights 10 ≤ weights 9 ∧
        5 * max m (2*m-(weights 6+weights 10+weights 7+weights 9)) ≤ 2*n) ∨
      ((weights 6:ℚ)+weights 10-((weights 7:ℚ)+weights 9) ≤ slack ∧
        (weights 7:ℚ)+weights 9-((weights 6:ℚ)+weights 10) ≤ slack ∧
        48 * max m (2*m-(weights 6+weights 10+weights 7+weights 9)) ≤ 19*n ∧ 18*slack ≤ n)) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ weights i) ∧
      (∑ i, selected i) = n/2 ∧ 50 * indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  obtain ⟨a,b,c,d,x,y,ha,hb,hc,hd,hx,hy,card,bound⟩ :=
    vegaWeightedBorderSelection n (weights 6) (weights 10) (weights 7) (weights 9)
      (weights 11) (weights 12) m slack available threshold
  refine ⟨indexTwoRedSelection weights a b c d x y, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [indexTwoRedSelection,ha,hb,hc,hd,hx,hy]
  · simp [Fin.sum_univ_succ,indexTwoRedSelection]
    omega
  · rw [indexTwoRedSelectionEdges]
    omega


theorem indexTwoRedDegreeBounds (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i)
    (minimum : ∀ i : Fin 13, i ≠ 0 → i ≠ 12 → n ≤ 3 * indexTwoWeightedDegree w i)
    (redLarge : n ≤ 10 * (w 0+w 1))
    (complementSlack :
      15 * (indexTwoWeightedDegree w 6 + indexTwoWeightedDegree w 7 +
        indexTwoWeightedDegree w 9 + indexTwoWeightedDegree w 10) ≤ 21 * n) :
    w 0+w 1 ≤ n/2 ∧
      n/2-(w 0+w 1) ≤ w 6+w 10+w 7+w 9+w 11+w 12 ∧
      w 7 ≤ w 6 ∧ w 10 ≤ w 9 ∧
      5 * max (n/2-(w 0+w 1)) (2*(n/2-(w 0+w 1))-(w 6+w 10+w 7+w 9)) ≤ 2*n := by
  have min2 := minimum 2 (by decide) (by decide)
  have min3 := minimum 3 (by decide) (by decide)
  have min4 := minimum 4 (by decide) (by decide)
  have min5 := minimum 5 (by decide) (by decide)
  have min6 := minimum 6 (by decide) (by decide)
  have min7 := minimum 7 (by decide) (by decide)
  have min8 := minimum 8 (by decide) (by decide)
  have min9 := minimum 9 (by decide) (by decide)
  have min10 := minimum 10 (by decide) (by decide)
  have min11 := minimum 11 (by decide) (by decide)
  simp only [weightedDegree2] at min2
  simp only [weightedDegree3] at min3
  simp only [weightedDegree4] at min4
  simp only [weightedDegree5] at min5
  simp only [weightedDegree6] at min6
  simp only [weightedDegree7] at min7
  simp only [weightedDegree8] at min8
  simp only [weightedDegree9] at min9
  simp only [weightedDegree10] at min10
  simp only [weightedDegree11] at min11
  simp only [weightedDegree6,weightedDegree7,weightedDegree9,weightedDegree10] at complementSlack
  simp [Fin.sum_univ_succ] at size
  have side₁ : w 7 ≤ w 6 := by linarith only [min3,min6,min10,size]
  have side₂ : w 10 ≤ w 9 := by linarith only [min3,min7,min9,size]
  have room : n ≤ 2*(w 0+w 1+w 6+w 10+w 7+w 9+w 11+w 12) := by
    linarith only [min2,min4,min5,min6,min7,min8,min11,size]
  have redUpper : 3*(w 0+w 1) ≤ n := by
    linarith only [min7,min9,size, Nat.zero_le (w 6), Nat.zero_le (w 10)]
  have span : 3*n ≤ 10*(w 0+w 1)+5*(w 6+w 10+w 7+w 9) := by
    linarith only [complementSlack,size]
  clear min2 min3 min4 min5 min6 min7 min8 min9 min10 min11 complementSlack size minimum
  refine ⟨by omega,by omega,side₁,side₂,?_⟩
  omega


theorem indexTwoRedCompletion (weights : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, weights i)
    (minimum : ∀ i : Fin 13, i ≠ 0 → i ≠ 12 → n ≤ 3 * indexTwoWeightedDegree weights i)
    (redLarge : n ≤ 10 * (weights 0+weights 1))
    (complementSlack :
      15 * (indexTwoWeightedDegree weights 6 + indexTwoWeightedDegree weights 7 +
        indexTwoWeightedDegree weights 9 + indexTwoWeightedDegree weights 10) ≤ 21 * n) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ weights i) ∧
      (∑ i, selected i) = n/2 ∧ 50 * indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  obtain ⟨fits, room, xOrder,yOrder, bound⟩ :=
    indexTwoRedDegreeBounds weights n size minimum redLarge complementSlack
  exact weightedRedSelection (slack := 0) weights (by omega) room
    (Or.inl ⟨xOrder,yOrder,bound⟩)

def indexTwoCycleXSide (w : Fin 13 → ℕ) : ℕ := w 5+w 6+w 7+w 12

def indexTwoCycleYSide (w : Fin 13 → ℕ) : ℕ := w 8+w 9+w 10+w 11

def indexTwoBorderSize (w : Fin 13 → ℕ) : ℕ := w 0+w 1+w 2+w 3+w 4

def indexTwoCycleXSelection (r₀ r₁ b₀ b₁ g xR xB xG y : ℕ) :
    Fin 13 → ℕ := ![r₀,r₁,b₀,b₁,g,xR,xB,xG,0,0,0,0,y]

theorem indexTwoCycleXEdges (r₀ r₁ b₀ b₁ g xr xb xg y : ℕ) :
    indexTwoWeightedDoubleEdges (indexTwoCycleXSelection r₀ r₁ b₀ b₁ g xr xb xg y) =
      2*(r₀*b₀+b₀*g+g*r₁+r₁*b₁+b₁*r₀+(r₀+r₁)*xr+(b₀+b₁)*xb+g*xg) := by
  unfold indexTwoWeightedDoubleEdges
  simp [Fin.sum_univ_succ,weightedDegree0,weightedDegree1,weightedDegree2,weightedDegree3,
    weightedDegree4,weightedDegree5,weightedDegree6,weightedDegree7,weightedDegree12,
    indexTwoCycleXSelection]
  ring

theorem indexTwoSmallBordersX {n : ℕ} (weights : Fin 13 → ℕ)
    (sumProfile : n = indexTwoBorderSize weights + indexTwoCycleXSide weights +
      indexTwoCycleYSide weights)
    (sideLarger : indexTwoCycleYSide weights ≤ indexTwoCycleXSide weights)
    (redSmall : 48*(weights 0+weights 1) ≤ 5*n)
    (blueSmall : 48*(weights 2+weights 3) ≤ 5*n)
    (greenSmall : 48*weights 4 ≤ 5*n)
    (degreeRed : n ≤ 3*indexTwoWeightedDegree weights 8)
    (degreeBlue : n ≤ 3*indexTwoWeightedDegree weights 9)
    (degreeGreen : n ≤ 3*indexTwoWeightedDegree weights 10) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ weights i) ∧
      (∑ i, selected i) = n/2 ∧ 50 * indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  by_cases independentHalf : n/2 ≤ indexTwoCycleXSide weights
  · obtain ⟨xr,xb,xg,y,z,hr,hb,hg,hy,hz,size⟩ :=
      chooseFiveCapacities (weights 5) (weights 6) (weights 7) (weights 12) 0 (n/2)
        (by simpa [indexTwoCycleXSide] using independentHalf)
    have zero : z = 0 := by omega
    refine ⟨indexTwoCycleXSelection 0 0 0 0 0 xr xb xg y,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [indexTwoCycleXSelection,hr,hb,hg,hy]
    · simpa [Fin.sum_univ_succ,indexTwoCycleXSelection,zero,Nat.add_assoc] using size
    · simp [indexTwoCycleXEdges]
  · let m := n/2-indexTwoCycleXSide weights
    have count : n/2 = indexTwoCycleXSide weights + m := by
      exact (Nat.add_sub_of_le (by omega)).symm
    have twice : 2*m ≤ indexTwoBorderSize weights := by
      have h : 2*(n/2) ≤ n := by omega
      omega
    obtain ⟨r₀,b₀,g,r₁,b₁,hR₀,hB₀,hG,hR₁,hB₁,subsetSize⟩ :=
      chooseFiveCapacities (weights 0) (weights 2) (weights 4) (weights 1) (weights 3)
        (2*m) (by unfold indexTwoBorderSize at twice; omega)
    obtain ⟨pr₀,pb₀,pg,pr₁,pb₁,hr₀,hb₀,hg,hr₁,hb₁,chosenSize,inside⟩ :=
      weightedPentagonSparseHalf r₀ b₀ g r₁ b₁
    have smallSize : pr₀+pb₀+pg+pr₁+pb₁=m := by rw [subsetSize] at chosenSize; omega
    rw [subsetSize, Nat.mul_pow] at inside
    have heightBound : 2*(indexTwoCycleXSide weights+m) ≤ n := by omega
    have xrCap : 48*(weights 5+m) ≤ 13*n := by
      rw [weightedDegree8] at degreeRed
      unfold indexTwoCycleXSide at heightBound
      omega
    have xbCap : 48*(weights 6+m) ≤ 13*n := by
      rw [weightedDegree9] at degreeBlue
      unfold indexTwoCycleXSide at heightBound
      omega
    have xgCap : 48*(weights 7+m) ≤ 13*n := by
      rw [weightedDegree10] at degreeGreen
      unfold indexTwoCycleXSide at heightBound
      omega
    let crossEdges := (pr₀+pr₁)*weights 5+(pb₀+pb₁)*weights 6+pg*weights 7
    have edgeSum : 48*crossEdges+48*m^2 ≤ 13*n*m := by
      have r := Nat.mul_le_mul_right (pr₀+pr₁) xrCap
      have b := Nat.mul_le_mul_right (pb₀+pb₁) xbCap
      have g := Nat.mul_le_mul_right pg xgCap
      have sum := Nat.add_le_add (Nat.add_le_add r b) g
      have lhs :
          48*(weights 5+m)*(pr₀+pr₁)+48*(weights 6+m)*(pb₀+pb₁)+48*(weights 7+m)*pg =
            48*crossEdges+48*m*(pr₀+pb₀+pg+pr₁+pb₁) := by dsimp [crossEdges]; ring
      have rhs : 13*n*(pr₀+pr₁)+13*n*(pb₀+pb₁)+13*n*pg =
          13*n*(pr₀+pb₀+pg+pr₁+pb₁) := by ring
      rw [lhs,rhs,smallSize] at sum
      simpa [pow_two,Nat.mul_assoc] using sum
    have edgeBound := smallBorderQuadraticBudget n m
      (pr₀*pb₀+pb₀*pg+pg*pr₁+pr₁*pb₁+pb₁*pr₀) crossEdges (by simpa using inside) edgeSum
    refine ⟨indexTwoCycleXSelection pr₀ pr₁ pb₀ pb₁ pg (weights 5) (weights 6) (weights 7) (weights 12),?_,?_,?_⟩
    · have r₀cap := hr₀.trans hR₀
      have r₁cap := hr₁.trans hR₁
      have b₀cap := hb₀.trans hB₀
      have b₁cap := hb₁.trans hB₁
      have gcap := hg.trans hG
      intro i
      fin_cases i <;> simp [indexTwoCycleXSelection,r₀cap,r₁cap,b₀cap,b₁cap,gcap]
    · simp [Fin.sum_univ_succ,indexTwoCycleXSelection]
      unfold indexTwoCycleXSide at count
      omega
    · rw [indexTwoCycleXEdges]
      unfold crossEdges at edgeBound
      omega


def swapIndexTwoSides : Fin 13 → Fin 13 := ![0,1,2,3,4,8,9,10,5,6,7,12,11]

theorem swapIndexTwoSidesInvolutive (i : Fin 13) :
    swapIndexTwoSides (swapIndexTwoSides i) = i :=
  (by decide : ∀ j, swapIndexTwoSides (swapIndexTwoSides j) = j) i

def swapIndexTwoSideWeights (w : Fin 13 → ℕ) : Fin 13 → ℕ := w ∘ swapIndexTwoSides

theorem swapIndexTwoSideSum (w : Fin 13 → ℕ) :
    (∑ i, swapIndexTwoSideWeights w i) = ∑ i, w i := by
  simp [Fin.sum_univ_succ,swapIndexTwoSideWeights,swapIndexTwoSides]
  ac_rfl

theorem swapIndexTwoSideEdges (w : Fin 13 → ℕ) :
    indexTwoWeightedDoubleEdges (swapIndexTwoSideWeights w) = indexTwoWeightedDoubleEdges w := by
  simp [indexTwoWeightedDoubleEdges,Fin.sum_univ_succ,swapIndexTwoSideWeights,swapIndexTwoSides,
    weightedDegree0,weightedDegree1,weightedDegree2,weightedDegree3,weightedDegree4,
    weightedDegree5,weightedDegree6,weightedDegree7,weightedDegree8,weightedDegree9,
    weightedDegree10,weightedDegree11,weightedDegree12]
  ring

theorem indexTwoSmallBorders (weights : Fin 13 → ℕ) (n : ℕ)
    (sumProfile : n = ∑ i, weights i)
    (redSmall : 48*(weights 0+weights 1) ≤ 5*n)
    (blueSmall : 48*(weights 2+weights 3) ≤ 5*n)
    (greenSmall : 48*weights 4 ≤ 5*n)
    (minimum : ∀ i : Fin 13, i ≠ 12 → n ≤ 3*indexTwoWeightedDegree weights i) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ weights i) ∧
      (∑ i, selected i) = n/2 ∧ 50 * indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  by_cases side : indexTwoCycleYSide weights ≤ indexTwoCycleXSide weights
  · refine indexTwoSmallBordersX weights ?_ side redSmall blueSmall greenSmall
      (minimum 8 (by decide)) (minimum 9 (by decide)) (minimum 10 (by decide))
    rw [sumProfile]
    simp [Fin.sum_univ_succ,indexTwoBorderSize,indexTwoCycleXSide,indexTwoCycleYSide]
    omega
  · let weightsSwap := swapIndexTwoSideWeights weights
    have totals : n = indexTwoBorderSize weightsSwap+indexTwoCycleXSide weightsSwap+
        indexTwoCycleYSide weightsSwap := by
      rw [sumProfile]
      simp [Fin.sum_univ_succ,indexTwoBorderSize,indexTwoCycleXSide,indexTwoCycleYSide,
        weightsSwap,swapIndexTwoSideWeights,swapIndexTwoSides]
      omega
    have sideSwap : indexTwoCycleYSide weightsSwap ≤ indexTwoCycleXSide weightsSwap := by
      simpa [indexTwoCycleXSide,indexTwoCycleYSide,weightsSwap,swapIndexTwoSideWeights,
        swapIndexTwoSides] using (le_of_lt (lt_of_not_ge side))
    obtain ⟨selected,capacity,card,edgeBound⟩ :=
      indexTwoSmallBordersX weightsSwap totals sideSwap redSmall blueSmall greenSmall
        (by simpa [weightsSwap,swapIndexTwoSideWeights,swapIndexTwoSides,weightedDegree5,
          weightedDegree8,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using minimum 5 (by decide))
        (by simpa [weightsSwap,swapIndexTwoSideWeights,swapIndexTwoSides,weightedDegree6,
          weightedDegree9,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using minimum 6 (by decide))
        (by simpa [weightsSwap,swapIndexTwoSideWeights,swapIndexTwoSides,weightedDegree7,
          weightedDegree10,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using minimum 7 (by decide))
    refine ⟨swapIndexTwoSideWeights selected,?_,?_,?_⟩
    · intro i
      simpa [weightsSwap,swapIndexTwoSideWeights,swapIndexTwoSidesInvolutive] using
        capacity (swapIndexTwoSides i)
    · rwa [swapIndexTwoSideSum]
    · rwa [swapIndexTwoSideEdges]


def indexTwoBlueSelection (w : Fin 13 → ℕ) (a b c d x y : ℕ) :
    Fin 13 → ℕ := ![0,0,w 2,w 3,0,a,0,c,d,0,b,x,y]

theorem indexTwoBlueSelectionEdges (w : Fin 13 → ℕ) (a b c d x y : ℕ) :
    indexTwoWeightedDoubleEdges (indexTwoBlueSelection w a b c d x y) =
      2 * twoBipartiteCenterEdges a b c d x y := by
  unfold indexTwoWeightedDoubleEdges
  simp [Fin.sum_univ_succ,weightedDegree2,weightedDegree3,weightedDegree5,
    weightedDegree7,weightedDegree8,weightedDegree10,weightedDegree11,weightedDegree12,
    indexTwoBlueSelection,twoBipartiteCenterEdges]
  ring

theorem weightedBlueSelection {n m slack : ℕ} (weights : Fin 13 → ℕ)
    (total : n / 2 = weights 2+weights 3+m)
    (available : m ≤ weights 5+weights 10+weights 7+weights 8+weights 11+weights 12)
    (threshold :
      (weights 7 ≤ weights 5 ∧ weights 10 ≤ weights 8 ∧
        5*max m (2*m-(weights 5+weights 10+weights 7+weights 8)) ≤ 2*n) ∨
      ((weights 5:ℚ)+weights 10-((weights 7:ℚ)+weights 8) ≤ slack ∧
        (weights 7:ℚ)+weights 8-((weights 5:ℚ)+weights 10) ≤ slack ∧
        48*max m (2*m-(weights 5+weights 10+weights 7+weights 8)) ≤ 19*n ∧ 18*slack ≤ n)) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ weights i) ∧
      (∑ i, selected i) = n/2 ∧ 50 * indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  obtain ⟨a,b,c,d,x,y,ha,hb,hc,hd,hx,hy,card,bound⟩ :=
    vegaWeightedBorderSelection n (weights 5) (weights 10) (weights 7) (weights 8)
      (weights 11) (weights 12) m slack available threshold
  refine ⟨indexTwoBlueSelection weights a b c d x y,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [indexTwoBlueSelection,ha,hb,hc,hd,hx,hy]
  · simp [Fin.sum_univ_succ,indexTwoBlueSelection]
    omega
  · rw [indexTwoBlueSelectionEdges]
    omega

theorem indexTwoBlueRoom (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i)
    (minimum : ∀ i : Fin 13, i ≠ 0 → i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i) :
    w 2+w 3 ≤ n/2 ∧ n/2-(w 2+w 3) ≤ w 5+w 10+w 7+w 8+w 11+w 12 := by
  have min1 := minimum 1 (by decide) (by decide)
  have min4 := minimum 4 (by decide) (by decide)
  have min5 := minimum 5 (by decide) (by decide)
  have min6 := minimum 6 (by decide) (by decide)
  have min7 := minimum 7 (by decide) (by decide)
  have min8 := minimum 8 (by decide) (by decide)
  have min9 := minimum 9 (by decide) (by decide)
  have min10 := minimum 10 (by decide) (by decide)
  have min11 := minimum 11 (by decide) (by decide)
  simp only [weightedDegree1] at min1
  simp only [weightedDegree4] at min4
  simp only [weightedDegree5] at min5
  simp only [weightedDegree6] at min6
  simp only [weightedDegree7] at min7
  simp only [weightedDegree8] at min8
  simp only [weightedDegree9] at min9
  simp only [weightedDegree10] at min10
  simp only [weightedDegree11] at min11
  simp [Fin.sum_univ_succ] at size
  have blueUpper : 3*(w 2+w 3) ≤ n := by
    linarith only [min5,min10,size,Nat.zero_le (w 7),Nat.zero_le (w 8)]
  have room : n ≤ 2*(w 2+w 3+w 5+w 10+w 7+w 8+w 11+w 12) := by
    linarith only [min1,min4,min5,min6,min7,min8,min9,min11,size,Nat.zero_le (w 0),Nat.zero_le (w 12)]
  clear min1 min4 min5 min6 min7 min8 min9 min10 min11 size minimum
  omega


theorem indexTwoBlueCompletion (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i)
    (minimum : ∀ i : Fin 13, i ≠ 0 → i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i)
    (threshold :
      (n ≤ 3 * indexTwoWeightedDegree w 0 ∧ n ≤ 10*(w 2+w 3) ∧
        15*(indexTwoWeightedDegree w 5+indexTwoWeightedDegree w 7+
          indexTwoWeightedDegree w 8+indexTwoWeightedDegree w 10) ≤ 21*n) ∨
      (5*n ≤ 48*(w 2+w 3) ∧
        18*(indexTwoWeightedDegree w 5+indexTwoWeightedDegree w 7+
          indexTwoWeightedDegree w 8+indexTwoWeightedDegree w 10) ≤ 25*n)) :
    ∃ selected : Fin 13 → ℕ, (∀ i, selected i ≤ w i) ∧
      (∑ i, selected i) = n/2 ∧ 50*indexTwoWeightedDoubleEdges selected ≤ 2*n^2 := by
  obtain ⟨fits,room⟩ := indexTwoBlueRoom w n size minimum
  let m := n/2-(w 2+w 3)
  let left := w 5+w 10
  let right := w 7+w 8
  have total : n/2 = w 2+w 3+m := (Nat.add_sub_of_le fits).symm
  have d5 := minimum 5 (by decide) (by decide)
  have d7 := minimum 7 (by decide) (by decide)
  have d8 := minimum 8 (by decide) (by decide)
  have d10 := minimum 10 (by decide) (by decide)
  rw [weightedDegree5] at d5
  rw [weightedDegree7] at d7
  rw [weightedDegree8] at d8
  rw [weightedDegree10] at d10
  simp [Fin.sum_univ_succ] at size
  rcases threshold with ⟨min0,big,smallSlack⟩ | ⟨big,smallSlack⟩
  · rw [weightedDegree0] at min0
    simp only [weightedDegree5,weightedDegree7,weightedDegree8,weightedDegree10] at smallSlack
    have orderX : w 7 ≤ w 5 := by linarith only [min0,d5,d10,size]
    have orderY : w 10 ≤ w 8 := by linarith only [min0,d7,d8,size]
    have span : 3*n ≤ 10*(w 2+w 3)+5*(w 5+w 10+w 7+w 8) := by
      linarith only [smallSlack,size]
    clear min0 d5 d7 d8 d10 smallSlack size minimum
    have cap : 5*max m (2*m-(w 5+w 10+w 7+w 8)) ≤ 2*n := by omega
    exact weightedBlueSelection (slack := 0) w total room (Or.inl ⟨orderX,orderY,cap⟩)
  · simp only [weightedDegree5,weightedDegree7,weightedDegree8,weightedDegree10] at smallSlack
    have span : 29*n ≤ 96*(w 2+w 3)+48*(w 5+w 10+w 7+w 8) := by
      linarith only [smallSlack,size,Nat.zero_le n]
    have diff1 : 18*left ≤ 18*right+n := by
      dsimp [left,right]
      linarith only [d7,d8,smallSlack]
    have diff2 : 18*right ≤ 18*left+n := by
      dsimp [left,right]
      linarith only [d5,d10,smallSlack]
    clear d5 d7 d8 d10 smallSlack size minimum
    let slack := max (left-right) (right-left)
    have cap : 48*max m (2*m-(w 5+w 10+w 7+w 8)) ≤ 19*n := by omega
    have slackCap : 18*slack ≤ n := by omega
    have bound1 : (w 5:ℚ)+w 10-((w 7:ℚ)+w 8) ≤ slack := by
      have h : w 5+w 10 ≤ w 7+w 8+slack := by omega
      have q : (w 5:ℚ)+w 10 ≤ (w 7:ℚ)+w 8+slack := by exact_mod_cast h
      linarith only [q]
    have bound2 : (w 7:ℚ)+w 8-((w 5:ℚ)+w 10) ≤ slack := by
      have h : w 7+w 8 ≤ w 5+w 10+slack := by omega
      have q : (w 7:ℚ)+w 8 ≤ (w 5:ℚ)+w 10+slack := by exact_mod_cast h
      linarith only [q]
    exact weightedBlueSelection w total room (Or.inr ⟨bound1,bound2,cap,slackCap⟩)


def indexTwoHasWeightedHalf (w : Fin 13 → ℕ) (n : ℕ) : Prop :=
  ∃ s : Fin 13 → ℕ, (∀ i, s i ≤ w i) ∧ (∑ i, s i) = n/2 ∧
    50*indexTwoWeightedDoubleEdges s ≤ 2*n^2

theorem indexTwoSmallCenters (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i)
    (minimum : ∀ i : Fin 13, i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i)
    (centersSmall : 15*(w 11+w 12) ≤ n) : indexTwoHasWeightedHalf w n := by
  have degree0 := minimum 0 (by decide)
  have degree3 := minimum 3 (by decide)
  have degree5 := minimum 5 (by decide)
  have degree6 := minimum 6 (by decide)
  have degree8 := minimum 8 (by decide)
  have degree9 := minimum 9 (by decide)
  simp [Fin.sum_univ_succ] at size
  rw [weightedDegree0] at degree0
  rw [weightedDegree3] at degree3
  rw [weightedDegree5] at degree5
  rw [weightedDegree6] at degree6
  rw [weightedDegree8] at degree8
  rw [weightedDegree9] at degree9
  have greenBelowRed : w 4 ≤ w 0+w 1 := by linarith only [size,degree0,degree5,degree8]
  have greenBelowBlue : w 4 ≤ w 2+w 3 := by linarith only [size,degree3,degree6,degree9]
  have redSlack : 15*(indexTwoWeightedDegree w 6+indexTwoWeightedDegree w 7+
      indexTwoWeightedDegree w 9+indexTwoWeightedDegree w 10) ≤ 21*n := by
    simp only [weightedDegree6,weightedDegree7,weightedDegree9,weightedDegree10]
    linarith only [size,degree5,degree8,centersSmall]
  have blueSlack : 15*(indexTwoWeightedDegree w 5+indexTwoWeightedDegree w 7+
      indexTwoWeightedDegree w 8+indexTwoWeightedDegree w 10) ≤ 21*n := by
    simp only [weightedDegree5,weightedDegree7,weightedDegree8,weightedDegree10]
    linarith only [size,degree6,degree9,centersSmall]
  have originalSize : n = ∑ i, w i := by simpa [Fin.sum_univ_succ] using size
  have nonnegN := Nat.zero_le n
  by_cases redSmall : 48*(w 0+w 1) ≤ 5*n
  · by_cases blueSmall : 48*(w 2+w 3) ≤ 5*n
    · exact indexTwoSmallBorders w n originalSize redSmall blueSmall (by linarith) minimum
    · exact indexTwoBlueCompletion w n originalSize (fun i _ h => minimum i h)
        (Or.inl ⟨minimum 0 (by decide),by linarith,blueSlack⟩)
  · exact indexTwoRedCompletion w n originalSize (fun i _ hi => minimum i hi) (by linarith) redSlack

theorem indexTwoOrderedBorderCriterion (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i)
    (minimum : ∀ i : Fin 13, i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i)
    (sizeCriterion : n ≤ 5*(w 11+w 12+w 4+w 0+w 3))
    (slackCriterion : 15*(w 11+w 12+w 4) ≤ 2*n+15*(w 0+w 3)) :
    indexTwoHasWeightedHalf w n := by
  have deg0 := minimum 0 (by decide)
  have deg3 := minimum 3 (by decide)
  have deg4 := minimum 4 (by decide)
  simp [Fin.sum_univ_succ] at size
  rw [weightedDegree0] at deg0
  rw [weightedDegree3] at deg3
  rw [weightedDegree4] at deg4
  have originalSize : n = ∑ i, w i := by simpa [Fin.sum_univ_succ] using size
  by_cases preferRed : indexTwoWeightedDegree w 6+indexTwoWeightedDegree w 9 ≤
      indexTwoWeightedDegree w 5+indexTwoWeightedDegree w 8
  · simp only [weightedDegree5,weightedDegree6,weightedDegree8,weightedDegree9] at preferRed
    have redSize : n ≤ 10*(w 0+w 1) := by linarith only [size,deg0,deg4,preferRed,sizeCriterion]
    have redSlack : 15*(indexTwoWeightedDegree w 6+indexTwoWeightedDegree w 7+
        indexTwoWeightedDegree w 9+indexTwoWeightedDegree w 10) ≤ 21*n := by
      simp only [weightedDegree6,weightedDegree7,weightedDegree9,weightedDegree10]
      linarith only [size,deg4,preferRed,slackCriterion]
    exact indexTwoRedCompletion w n originalSize (fun i _ hi => minimum i hi) redSize redSlack
  · simp only [weightedDegree5,weightedDegree6,weightedDegree8,weightedDegree9] at preferRed
    have blueSize : n ≤ 10*(w 2+w 3) := by linarith only [size,deg3,deg4,preferRed,sizeCriterion]
    have blueSlack : 15*(indexTwoWeightedDegree w 5+indexTwoWeightedDegree w 7+
        indexTwoWeightedDegree w 8+indexTwoWeightedDegree w 10) ≤ 21*n := by
      simp only [weightedDegree5,weightedDegree7,weightedDegree8,weightedDegree10]
      linarith only [size,deg4,preferRed,slackCriterion]
    exact indexTwoBlueCompletion w n originalSize (fun i _ hi => minimum i hi)
      (Or.inl ⟨minimum 0 (by decide),blueSize,blueSlack⟩)


def vegaPhiPerm : Equiv.Perm (Fin 13) where
  toFun := ![11,10,7,12,4,6,9,1,5,8,2,3,0]
  invFun := ![12,7,10,11,4,8,5,2,9,6,1,0,3]
  left_inv := by decide
  right_inv := by decide

def vegaPsiPerm : Equiv.Perm (Fin 13) where
  toFun := ![0,9,8,3,7,5,6,4,2,1,11,10,12]
  invFun := ![0,9,8,3,7,5,6,4,2,1,11,10,12]
  left_inv := by decide
  right_inv := by decide

theorem vegaPhiAdj (i j : Fin 13) :
    indexTwoGraph.Adj (vegaPhiPerm i) (vegaPhiPerm j) ↔ indexTwoGraph.Adj i j :=
  (by decide : ∀ a b : Fin 13, indexTwoGraph.Adj (vegaPhiPerm a) (vegaPhiPerm b) ↔
    indexTwoGraph.Adj a b) i j

theorem vegaPsiAdj (i j : Fin 13) (hi : i ≠ 12) (hj : j ≠ 12) :
    indexTwoGraph.Adj (vegaPsiPerm i) (vegaPsiPerm j) ↔ indexTwoGraph.Adj i j :=
  (by decide : ∀ a b : Fin 13, a ≠ 12 → b ≠ 12 →
    (indexTwoGraph.Adj (vegaPsiPerm a) (vegaPsiPerm b) ↔ indexTwoGraph.Adj a b)) i j hi hj

def vegaReweight (p : Equiv.Perm (Fin 13)) (w : Fin 13 → ℕ) : Fin 13 → ℕ :=
  w ∘ p.symm

theorem vegaReweightSum (p : Equiv.Perm (Fin 13)) (w : Fin 13 → ℕ) :
    (∑ i, vegaReweight p w i) = ∑ i, w i :=
  Equiv.sum_comp p.symm w

theorem vegaReweightDegree (p : Equiv.Perm (Fin 13)) (w : Fin 13 → ℕ) (i : Fin 13)
    (adjacency : ∀ j, w j ≠ 0 →
      (indexTwoGraph.Adj (p i) (p j) ↔ indexTwoGraph.Adj i j)) :
    indexTwoWeightedDegree (vegaReweight p w) (p i) = indexTwoWeightedDegree w i := by
  simp only [indexTwoWeightedDegree,Finset.sum_filter]
  rw [← Equiv.sum_comp p (fun j => if indexTwoGraph.Adj (p i) j then vegaReweight p w j else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [vegaReweight,Function.comp_apply,Equiv.symm_apply_apply]
  by_cases zero : w j = 0
  · simp [zero]
  · simp [adjacency j zero]

theorem vegaReweightEdges (p : Equiv.Perm (Fin 13)) (w : Fin 13 → ℕ)
    (adjacency : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      (indexTwoGraph.Adj (p i) (p j) ↔ indexTwoGraph.Adj i j)) :
    indexTwoWeightedDoubleEdges (vegaReweight p w) = indexTwoWeightedDoubleEdges w := by
  unfold indexTwoWeightedDoubleEdges
  rw [← Equiv.sum_comp p (fun i => vegaReweight p w i *
    indexTwoWeightedDegree (vegaReweight p w) i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vegaReweight,Function.comp_apply,Equiv.symm_apply_apply]
  by_cases zero : w i = 0
  · simp [zero]
  · rw [show w ∘ p.symm = vegaReweight p w by rfl, vegaReweightDegree p w i
      (fun j nz => adjacency i j zero nz)]

theorem vegaTransferHalf (p : Equiv.Perm (Fin 13)) (w : Fin 13 → ℕ) (n : ℕ)
    (adjacency : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      (indexTwoGraph.Adj (p i) (p j) ↔ indexTwoGraph.Adj i j))
    (found : indexTwoHasWeightedHalf (vegaReweight p w) n) : indexTwoHasWeightedHalf w n := by
  obtain ⟨s,capacity,card,edgeCount⟩ := found
  let t := vegaReweight p.symm s
  have bound (i : Fin 13) : t i ≤ w i := by
    simpa [t,vegaReweight] using capacity (p i)
  have exactSelection : vegaReweight p t = s := by
    ext i
    simp [t,vegaReweight]
  have edges := vegaReweightEdges p t (fun i j hi hj => adjacency i j
    (by have := bound i; omega) (by have := bound j; omega))
  rw [exactSelection] at edges
  refine ⟨t,bound,?_,?_⟩
  · simpa [t,vegaReweightSum] using card
  · rwa [← edges]


theorem indexTwoFullWithSmallerCenters (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i) (minimum : ∀ i, n ≤ 3*indexTwoWeightedDegree w i)
    (orientation : w 11+w 12 ≤ w 0+w 3) : indexTwoHasWeightedHalf w n := by
  by_cases small : 15*(w 11+w 12) ≤ n
  · exact indexTwoSmallCenters w n size (fun i _ => minimum i) small
  have d0 := minimum 0
  have d3 := minimum 3
  have d4 := minimum 4
  have d5 := minimum 5
  have d6 := minimum 6
  have d7 := minimum 7
  have d8 := minimum 8
  have d9 := minimum 9
  have d10 := minimum 10
  have d11 := minimum 11
  have d12 := minimum 12
  simp only [weightedDegree0] at d0
  simp only [weightedDegree3] at d3
  simp only [weightedDegree4] at d4
  simp only [weightedDegree5] at d5
  simp only [weightedDegree6] at d6
  simp only [weightedDegree7] at d7
  simp only [weightedDegree8] at d8
  simp only [weightedDegree9] at d9
  simp only [weightedDegree10] at d10
  simp only [weightedDegree11] at d11
  simp only [weightedDegree12] at d12
  have sum := size
  simp [Fin.sum_univ_succ] at sum
  have greenDominates : w 0+w 3 ≤ w 4 := by linarith only [d4,d7,d10,sum]
  have greenBelowRed : w 4 ≤ w 0+w 1 := by linarith only [d0,d5,d8,sum]
  have greenBelowBlue : w 4 ≤ w 2+w 3 := by linarith only [d3,d6,d9,sum]
  have greenUpper : 9*w 4 ≤ n := by
    linarith only [d11,d12,sum,greenBelowRed,greenBelowBlue]
  apply indexTwoOrderedBorderCriterion w n size (fun i _ => minimum i)
  · linarith only [small,orientation,greenDominates]
  · linarith only [orientation,greenUpper,Nat.zero_le n]

theorem indexTwoFullWeighted (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i) (minimum : ∀ i, n ≤ 3*indexTwoWeightedDegree w i) :
    indexTwoHasWeightedHalf w n := by
  by_cases orientation : w 11+w 12 ≤ w 0+w 3
  · exact indexTwoFullWithSmallerCenters w n size minimum orientation
  · apply vegaTransferHalf vegaPhiPerm w n (fun i j _ _ => vegaPhiAdj i j)
    apply indexTwoFullWithSmallerCenters _ n
    · rwa [vegaReweightSum]
    · intro i
      have d := vegaReweightDegree vegaPhiPerm w (vegaPhiPerm.symm i)
        (fun j _ => vegaPhiAdj _ j)
      simpa using (show n ≤ 3*indexTwoWeightedDegree (vegaReweight vegaPhiPerm w)
          (vegaPhiPerm (vegaPhiPerm.symm i)) by rw [d]; exact minimum _)
    · simp [vegaReweight,vegaPhiPerm]
      omega


theorem indexTwoDeletedOriented (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i) (deleted : w 12 = 0)
    (minimum : ∀ i : Fin 13, i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i)
    (xLarge : n < 15*w 11) (ygLarge : n < 15*w 10)
    (orientation : w 11+w 4 ≤ w 10+w 7) :
    indexTwoHasWeightedHalf w n := by
  let v := vegaReweight vegaPhiPerm w
  have vSize : n = ∑ i, v i := by simpa [v,vegaReweightSum] using size
  have vMin (i : Fin 13) (notZero : i ≠ 0) :
      n ≤ 3*indexTwoWeightedDegree v i := by
    have d := vegaReweightDegree vegaPhiPerm w (vegaPhiPerm.symm i)
      (fun j _ => vegaPhiAdj _ j)
    have notY : vegaPhiPerm.symm i ≠ 12 := by
      intro y
      have := congrArg vegaPhiPerm y
      have atZero : vegaPhiPerm (12:Fin 13) = 0 := by decide
      exact notZero (by simpa [atZero] using this)
    simpa [v] using (show n ≤ 3*indexTwoWeightedDegree (vegaReweight vegaPhiPerm w)
        (vegaPhiPerm (vegaPhiPerm.symm i)) by rw [d]; exact minimum _ notY)
  have vMin' (i : Fin 13) (h : i ≠ 0) (_ : i ≠ 12) := vMin i h
  have vRed : v 0+v 1 = w 7 := by simp [v,vegaReweight,vegaPhiPerm,deleted]
  have vBlue : v 2+v 3 = w 10+w 11 := by simp [v,vegaReweight,vegaPhiPerm]
  have vGreen : v 4 = w 4 := by rfl
  have vCenters : v 11+v 12 = w 0+w 3 := by rfl
  let blueDegrees := indexTwoWeightedDegree v 5+indexTwoWeightedDegree v 7+
    indexTwoWeightedDegree v 8+indexTwoWeightedDegree v 10
  by_cases lowSlack : 18*blueDegrees ≤ 25*n
  · apply vegaTransferHalf vegaPhiPerm w n (fun i j _ _ => vegaPhiAdj i j)
    apply indexTwoBlueCompletion v n vSize vMin'
    exact Or.inr ⟨by rw [vBlue]; linarith only [xLarge,ygLarge,Nat.zero_le n],lowSlack⟩
  have d0 := minimum 0 (by decide)
  have d3 := minimum 3 (by decide)
  have d4 := minimum 4 (by decide)
  have d7 := minimum 7 (by decide)
  have d10 := minimum 10 (by decide)
  simp only [weightedDegree0] at d0
  simp only [weightedDegree3] at d3
  simp only [weightedDegree4] at d4
  simp only [weightedDegree7] at d7
  simp only [weightedDegree10] at d10
  have wSum := size
  simp [Fin.sum_univ_succ,deleted] at wSum
  have missedBelowGreen : w 0+w 3 ≤ w 4 := by
    rw [deleted] at d10
    linarith only [wSum,d4,d7,d10]
  have smallXGreen : 6*(w 11+w 4) ≤ n := by
    linarith only [wSum,d0,d3,orientation]
  have vSum := vSize
  simp [Fin.sum_univ_succ] at vSum
  have vD1 := vMin 1 (by decide)
  have vD4 := vMin 4 (by decide)
  have vD5 := vMin 5 (by decide)
  have vD6 := vMin 6 (by decide)
  have vD7 := vMin 7 (by decide)
  have vD8 := vMin 8 (by decide)
  have vD9 := vMin 9 (by decide)
  have vD10 := vMin 10 (by decide)
  simp only [weightedDegree1] at vD1
  simp only [weightedDegree4] at vD4
  simp only [weightedDegree5] at vD5
  simp only [weightedDegree6] at vD6
  simp only [weightedDegree7] at vD7
  simp only [weightedDegree8] at vD8
  simp only [weightedDegree9] at vD9
  simp only [weightedDegree10] at vD10
  simp only [blueDegrees,weightedDegree5,weightedDegree7,weightedDegree8,weightedDegree10] at lowSlack
  have missedLarge : n < 18*(w 0+w 3) := by
    linarith only [vSum,vCenters,vD6,vD9,lowSlack]
  have difference : n+18*(w 10+w 11) < 18*(w 7+w 4) := by
    linarith only [vSum,vRed,vBlue,vGreen,vD1,vD4,lowSlack,Nat.zero_le (v 0)]
  by_cases largeEnough : n ≤ 5*(w 11+w 4+w 0+w 3)
  · apply indexTwoOrderedBorderCriterion w n size minimum
    · simpa [deleted] using largeEnough
    · rw [deleted,Nat.add_zero]
      linarith only [smallXGreen,missedLarge,Nat.zero_le n]
  · have missedSmall : 15*(w 0+w 3) ≤ n := by
      linarith only [largeEnough,xLarge,missedBelowGreen]
    have redLarge : n ≤ 10*(v 0+v 1) := by
      rw [vRed]
      linarith only [largeEnough,difference,missedLarge,xLarge,ygLarge,Nat.zero_le n]
    have redSlack :
        15*(indexTwoWeightedDegree v 6+indexTwoWeightedDegree v 7+
          indexTwoWeightedDegree v 9+indexTwoWeightedDegree v 10) ≤ 21*n := by
      simp only [weightedDegree6,weightedDegree7,weightedDegree9,weightedDegree10]
      linarith only [vSum,vCenters,vD5,vD8,missedSmall]
    exact vegaTransferHalf vegaPhiPerm w n (fun i j _ _ => vegaPhiAdj i j)
      (indexTwoRedCompletion v n vSize vMin' redLarge redSlack)


theorem indexTwoDeletedWeighted (w : Fin 13 → ℕ) (n : ℕ)
    (size : n = ∑ i, w i) (deleted : w 12 = 0)
    (minimum : ∀ i : Fin 13, i ≠ 12 → n ≤ 3*indexTwoWeightedDegree w i) :
    indexTwoHasWeightedHalf w n := by
  by_cases smallX : 15*w 11 ≤ n
  · exact indexTwoSmallCenters w n size minimum (by simpa [deleted] using smallX)
  let v := vegaReweight vegaPsiPerm w
  have vSize : n = ∑ i, v i := by simpa [v,vegaReweightSum] using size
  have vZero : v 12 = 0 := by simpa [v,vegaReweight,vegaPsiPerm] using deleted
  have vMin (i : Fin 13) (hi : i ≠ 12) :
      n ≤ 3*indexTwoWeightedDegree v i := by
    have equiv : ∀ j : Fin 13, vegaPsiPerm.symm j = 12 ↔ j = 12 := by decide
    have notY : vegaPsiPerm.symm i ≠ 12 := fun bad => hi ((equiv i).mp bad)
    have degree := vegaReweightDegree vegaPsiPerm w (vegaPsiPerm.symm i)
      (fun j nz => vegaPsiAdj _ _ notY (by intro h; exact nz (h ▸ deleted)))
    simpa [v] using (show n ≤ 3*indexTwoWeightedDegree (vegaReweight vegaPsiPerm w)
        (vegaPsiPerm (vegaPsiPerm.symm i)) by rw [degree]; exact minimum _ notY)
  have compatible (i j : Fin 13) (hi : w i ≠ 0) (hj : w j ≠ 0) :
      indexTwoGraph.Adj (vegaPsiPerm i) (vegaPsiPerm j) ↔ indexTwoGraph.Adj i j :=
    vegaPsiAdj _ _ (by intro h; exact hi (h ▸ deleted)) (by intro h; exact hj (h ▸ deleted))
  by_cases smallYg : 15*w 10 ≤ n
  · apply vegaTransferHalf vegaPsiPerm w n compatible
    apply indexTwoSmallCenters v n vSize vMin
    simpa [v,vegaReweight,vegaPsiPerm,deleted] using smallYg
  by_cases oriented : w 11+w 4 ≤ w 10+w 7
  · exact indexTwoDeletedOriented w n size deleted minimum
      (lt_of_not_ge smallX) (lt_of_not_ge smallYg) oriented
  · apply vegaTransferHalf vegaPsiPerm w n compatible
    apply indexTwoDeletedOriented v n vSize vZero vMin
    · simpa [v,vegaReweight,vegaPsiPerm] using lt_of_not_ge smallYg
    · simpa [v,vegaReweight,vegaPsiPerm] using lt_of_not_ge smallX
    · simpa [v,vegaReweight,vegaPsiPerm] using le_of_lt (lt_of_not_ge oriented)


theorem indexTwoDegreeFromClassification {n : ℕ} (G : SimpleGraph (Fin n))
    (classOf : Fin n → Fin 13)
    (adjacency : ∀ u v, G.Adj u v ↔ indexTwoGraph.Adj (classOf u) (classOf v))
    (u : Fin n) :
    (G.neighborSet u).ncard =
      indexTwoWeightedDegree (fun i => (Finset.univ.filter fun v => classOf v = i).card)
        (classOf u) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  change (G.neighborFinset u).card = _
  rw [G.neighborFinset_eq_filter]
  unfold indexTwoWeightedDegree
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (Finset.univ.filter (indexTwoGraph.Adj (classOf u))) classOf]
  congr 1
  ext v
  simp [adjacency]

theorem sparseHalfForFullOrDeletedIndexTwo {n : ℕ} (G : SimpleGraph (Fin n))
    (deleteY : Bool) (f : Fin n → VegaVertex 2)
    (blowup : VegaBlowup G deleteY false f) (minimum : OneThirdMinimumDegree G) :
    HasSparseHalf G := by
  classical
  let classOf := indexTwoVerticesEquiv.symm ∘ f
  let weights (i : Fin 13) := (Finset.univ.filter fun v => classOf v = i).card
  have classEq (v : Fin n) : indexTwoVertices (classOf v) = f v :=
    indexTwoVerticesEquiv.apply_symm_apply (f v)
  have allAllowed (v : VegaVertex 2) : VegaAllowed false false v := by
    cases v <;> simp [VegaAllowed]
  have edges (u v : Fin n) : G.Adj u v ↔ indexTwoGraph.Adj (classOf u) (classOf v) := by
    rw [blowup.2.2 u v]
    change VegaAdj deleteY false (f u) (f v) ↔
      VegaAdj false false (indexTwoVertices (classOf u)) (indexTwoVertices (classOf v))
    rw [classEq u,classEq v]
    simp [VegaAdj,blowup.1 u,blowup.1 v,allAllowed]
  have size : n = ∑ i, weights i := by
    simpa [weights] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 13)))
      (f := classOf) (by simp))
  have minWeight (i : Fin 13) (allowed : VegaAllowed deleteY false (indexTwoVertices i)) :
      n ≤ 3*indexTwoWeightedDegree weights i := by
    obtain ⟨u, atClass⟩ := blowup.2.1 (indexTwoVertices i) allowed
    have same : classOf u = i := by
      change indexTwoVerticesEquiv.symm (f u) = i
      rw [atClass]
      exact indexTwoVerticesEquiv.symm_apply_apply i
    have lower : n < 3*(G.neighborSet u).ncard := minimum u
    rw [indexTwoDegreeFromClassification G classOf edges u,same] at lower
    exact lower.le
  have chosen : indexTwoHasWeightedHalf weights n := by
    cases deleteY with
    | false => exact indexTwoFullWeighted weights n size (fun i => minWeight i (allAllowed _))
    | true =>
      have deleted : weights 12 = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro u _ atY
        have allowed := blowup.1 u
        rw [← classEq u,atY] at allowed
        exact (indexTwoAllExceptApexY 12).mp allowed rfl
      exact indexTwoDeletedWeighted weights n size deleted
        (fun i hi => minWeight i ((indexTwoAllExceptApexY i).mpr hi))
  obtain ⟨selected,capacity,card,edgeBound⟩ := chosen
  exact sparseHalfFromWeightedBlowup G indexTwoGraph classOf edges selected capacity card edgeBound

end VegaIndexTwo
