# LeanMqtt

A work-in-progress formally verified parser and serializer for the MQTT 5.0 network protocol, written in Lean 4. 

This project uses dependent types to enforce correct-by-construction packet modeling. It also provides proofs for parser roundtrip (completeness) and reconstruction (soundness) across the implemented protocol layers. The current phase of the project will be presented at [SBLP 2026](https://cbsoft.sbc.org.br/2026/en/symposiums/sblp/call/), and the most up-to-date code can be found in the [project's GitHub repository](https://github.com/edusporto/lean-mqtt).

The main contribution of the current version of the project is the availability of working, compiling proofs of correctness for the code. Since Lean 4 is an interactive theorem prover as well as a programming language, building the project will (1) verify all proofs and (2) compile the executable inside the `.lake` directory.

## Paper

The paper to be presented at SBLP can be found in [paper.pdf](./paper.pdf).

## Requirements

To build the project, you will need a working Lean 4 toolchain. To install it, check the instructions at the [official Lean 4 website](https://lean-lang.org/install/). The website recommends installing Lean either via VSCode or manually. We recommend manually installing Lean via [`elan`](https://github.com/leanprover/elan).

## Installation

The main contribution in this phase of the project is the collection of working proofs. Since Lean verifies proofs at compile-time, the process of performing formal verification is simply calling the compiler. To compile the code and verify all proofs, run:

```bash
lake build
```

A successful run of `lake build` shows that the proofs discussed in the paper are verified by the Lean kernel, thus, the parser is sound and complete. It is possible to execute the generated binary at `.lake/build/bin/leanmqtt`, however, it currently does not run the parser.

The current phase of the project focuses on the verification of the parser properties. Thus, we currently only implement the parser, with future work planned on implementing the full MQTT broker/client.

## Documentation

The code is thoroughly documented using the standard Lean tooling. To build the documentation as an HTML website, check out the instructions in the [`doc-gen4` repository](https://github.com/leanprover/doc-gen4). Alternatively, the commands below will build the documentation and serve it as a local web server in port 8080 using Python. This process may take a few minutes to finish running.

```
cd docbuild
lake build LeanMqtt:docs
cd .lake/build/doc
python3 -m http.server 8080
```

## Specification Conformance

We evaluate the implementation's adherence to the official specification through a measure of _conformance statements_. More information is found at [the `conformance.md` file](./conformance.md).

## Project Structure

The project structure follows the standard used in Lean 4. To facilitate artifact review, we list all the top-level files and directories below.

- `docbuild/`: Contains the necessary files to build the HTML documentation of the project.
- `LeanMqtt/`: Contains the core source code for the project.
- `.gitignore`: Contains files to be ignored by `git`.
- `conformance.md`: Includes a classification performed by the authors of the conformance statements found in the [official MQTT 5.0 specification](https://mqtt.org/mqtt-specification/).
- `lake-manifest.json`: Lockfile used by the Lake package manager, records dependency versions.
- `lakefile.toml`: Contains meta-data about the Lean project and dependencies.
- `LICENSE`: Apache 2.0 license for the project.
- `README`: Contains information about the project.
- `Main.lean`: Contains the executable code of the project. Currently unused, since the main artifact in this version of the project is the collection of working proofs.
- `paper.pdf`: Paper about the project to be presented at SBLP 2026.

### Source Code

The core source code is located in the `LeanMqtt/` directory, mirroring the MQTT protocol hierarchy:

* **`Primitives/`**: Base protocol types and custom parser combinators.
  * **Protocol types**:
    * `UInt`: unsigned, fixed-width integers.
    * `Str`: length-prefixed UTF-8 strings and binary data.
    * `VarInt`: variable-length unsigned integers.
  * **Parser combinators**:
    * `ConstVal`: type for values that must be equal to a given constant.
    * `OptType`: type for values that may or may not be present given a predicate.
    * `PredType`: type for values that must respect a given list of predicates.
    * `SizedList`: type for lists of arbitrary values preceded by their total byte size.
* **`Packets/`**: The packet data structures, representing the three parts that form a packet (Fixed Header, Variable Header, Payload) and additional definitions.
  * `FixedHeader`: fixed-structure header for packets.
  * `VarHeader`: variable-structure header for packets, depending on the packet type.
  * `Payload`: packet type-specific information. Currently unimplemented.
  * `ReasonCode`: represent codes for errors and successes during protocol communication.
* **`Core/`**: Core definitions for parsers and codecs.
  * `Parser`: contains the monadic definition for parsers.
  * `Codec.lean`: defines a type class for codecs (parser + serialization) and lawful codecs (roundtrip + reconstruction proofs).
  * `WithByteSize.lean`: defines machinery for byte size calculation.
* **`Helpers/`**: Additional macros or proofs that support the rest of the code.

Most modules are split into two files:
* `Basic.lean`: Contains the data structures, serializers, and parsers.
* `Proofs.lean`: Contains the formal verification theorems (satisfying the `LawfulCodec` and `LawfulByteSize` type classes).

## Current Status & Future Work

The library currently implements and verifies MQTT fixed headers, variable headers, and properties.

Next steps:
- Finish modeling and verifying the payload layer.
- Build metaprogramming macros to automate packet structure generation.
- Extract the core combinators into a generalized embedded Domain-Specific Language (eDSL) for verifiable network parsing.
