import Lake
open Lake DSL

package QCPFInvariants where
  -- Self-contained Lean 4.14.0 invariant proofs for QCPF (zero Mathlib dependency).

@[default_target]
lean_lib QCPFInvariants where
  roots := #[
    `SU2CayleyNorm,
    `JointNullspace,
    `RNSClockPeriod,
    `GudermannianBridge,
    `CnoidalQuadrature,
    `DarkSectorAndHolonomy,
    `CompetingHazardAndQQ,
    `BilateralSheafAndBAC,
    `FLINTAndIkedaStencils,
    `SpacetimeAndCausalDiamond,
    `ModularLanglandsAndContextuality,
    `GenesisPrimeTensionAndCayleyPassivity,
    `ChiralDMAndVariationalPhi4,
    `HarmonicChordAndNestedCavity,
    `VernierPLLAndTelescopingNucleus,
    `BilateralZeroDivisorAndCliffordErgodicity,
    `VortexDipoleSwizzleAndDualPrimeGraph,
    `SpinorLoopedLoxoRelAndLLB,
    `ShtukaJetAndPhaseLoopCollapse,
    `OctonionicAgencyAndCommunicatingCells,
    `IsingLayerJSpaceAndWitnessShells,
    `PostFP32TilesMooseLiftsAndWholeBrain2PC,
    `OzakiGramFreeGenomicTernaryAndGodement,
    `HypergridPascalGrayAndAnchoring,
    `HalfAddressZeroCarryAndPlasticitySafety,
    `QuaternionicHopfMinCycAndFermatJetRing,
    `BiphasicCombinatorTesseractAnd3DLaminarVorticity
  ]
