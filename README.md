# Erdős 7 · Coberturas impares y la cota de diez primos

**Estado de la prueba en Lean — parcial.** El objetivo es probar $\omega(Q)\ge10$ para toda familia finita de congruencias que cubre los enteros con módulos impares, distintos dos a dos y mayores que uno. Aquí $Q$ es el mínimo común múltiplo de los módulos. El enunciado global aún requiere una demostración de `OddCoverMixed.CoversLayouts OddCoverAudit.rows` o una condición suficiente para ella.

## Avance de la revisión 14

El kernel verificó [Region.bill_le_vertices](Lean/NestedBill14.lean). Este teorema acota la suma del coste marginal sobre la ventana real mediante los costes anidados de 140 vértices, usando una sola distribución. Incluye la recursión completa de los primos de 7 a 29. Para evaluar cada coste solo se necesitan los residuos de las posiciones módulo 9 y 5. La [nota matemática](note/Vertices14.md) explica cómo se obtiene la reducción y qué falta.

La cadena verificada es

$$
\mathrm{Vertices14}\Rightarrow\mathrm{Upper14}\Rightarrow\mathrm{Goal13}
\Rightarrow\mathrm{CoversLayouts}(\mathrm{rows})\Rightarrow\omega(Q)\ge10.
$$

**Falta probar la primera premisa.** El [tipo completo en Lean](logs/Vertices14.log) conserva el argumento explícito de tipo `Vertices14`. También hay una vía sin tablas en [Direct14.lean](Lean/Direct14.lean), con su propia premisa abierta.

| Comprobación | Resultado |
|---|---|
| [Reducción de alturas](Lean/Compact14.lean) | Basta la caja $(21,14,12,9,9,8,7,7,7)$ con margen medio superior a $1/703125000$. La cota de la cola se comprobó en el kernel. |
| [Reservas](Lean/All14.lean) y [holgura](Lean/RowGap14.lean) | 282 660 denominadores reconstruidos y comparaciones de costes, con diferencia mínima de $187/10^9$ tras normalizar. |
| [Selección condicionada](Lean/Choose14.lean) | Una fila coincidente para cada clave de las 1 903 certificadas, dadas las marcas correspondientes. |
| [Separación de vértices](Lean/Fifty14.lean) | Para una configuración fija bastan 50 valores para reconstruir 140 costes exactos antes del redondeo y de los máximos. |

## Restricción incondicional de la revisión 13

El resultado anterior impone una condición necesaria para cualquier excepción, sin tope en los exponentes de los módulos. Ordenamos crecientemente los primos de $Q$ y completamos con ceros las coordenadas ausentes. Si hay a lo sumo nueve primos, deben existir cuatro módulos distintos cuyos últimos siete exponentes coincidan, con al menos uno positivo. Cada uno de los cuatro tiene su vector completo de exponentes acotado coordenada a coordenada por $(6,4,3,2,2,2,2,2,2)$.

En la tabla comprimida y recortada a esa caja, al menos **59 521 de 455 625** puntos son libres y tienen cuatro etiquetas activas con igual cofactor. Las cuatro pueden variar entre puntos. La demostración completa de esta restricción se encuentra en [Collision13.lean](Lean/Collision13.lean), en los teoremas `forced_short` y `forced_moduli`. El ejemplo de [Example13.lean](Lean/Example13.lean) demuestra que incluso el 100 % de coincidencias es compatible con dejar palabras sin cubrir. El [suplemento matemático](note/Margen13.md) explica la prueba y sus límites.

| Módulo | Alcance |
|---|---|
| [Realize13.lean](Lean/Realize13.lean) y [PressureBound13.lean](Lean/PressureBound13.lean) | Equivalencia de la realización universal con hallar un punto libre de precio menor que uno. El precio está acotado por $12974942609/15519504000$ cuando hay a lo sumo tres incidencias por cofactor. |
| [Quarter13.lean](Lean/Quarter13.lean) y [Area13.lean](Lean/Area13.lean) | Área libre superior a un cuarto del plano y existencia de una ventana preparada para cada etapa. |
| [Normalize13.lean](Lean/Normalize13.lean) | Separación de los costes por cofactor y control uniforme de la parte constante. |
| [Assign13.lean](Lean/Assign13.lean) | Elección de filas para las 868 ramas terminales y las dos proyecciones, con 14 980 comprobaciones de reservas escalares en Lean. |
| [Finite13.lean](Lean/Finite13.lean) y [Full13.lean](Lean/Full13.lean) | Reducción suficiente a una tabla maximal de alturas fijas y posiciones finitas. |
| [Audit12.lean](Lean/Audit12.lean) | Desigualdades estrictas para 282 660 pares de enteros. El teorema de rango diez de ese archivo es condicional. |

## Qué falta para el teorema global

Se debe demostrar que para cada asignación de residuos existe una regla común que acote los costes en todos los vértices. Los dos casos se especifican en [Vertices14.lean](Lean/Vertices14.lean). La comprobación de las reservas y de las desigualdades numéricas almacenadas deja abierta la justificación universal de las cotas superiores. El cálculo externo es una propuesta para auditar.

## Reproducción

Desde la raíz de una copia limpia, comprobar la integridad y ejecutar los controles rápidos con Python 3.12 estándar.

```sh
sha256sum -c SHA256SUMS
bash checks/quick.sh
```

### Control rápido de los datos finales

Con Python 3 estándar, ejecutar `cd exact && python3 bounds.py && cd ..`. El programa recorre los enteros guardados y exige exactamente las 868 claves de la última subdivisión. El mayor cociente entre los exportados, antes de redondear hacia arriba, es 9 120 124 813 / 9 120 125 000. Para verificar cómo se calcularon esos enteros hay que ejecutar la reproducción completa. La orden `python3 checks/negative.py` comprueba además que el control rápido rechaza un coste inflado, una reserva nula y una rama duplicada en lugar de otra. Usa copias temporales.

### 1. Verificación aritmética externa

Entorno utilizado en Linux x86_64 con Python 3.12, NumPy 2.3.5, g++ con C++17 y Bash. Usar enteros de 64 bits para NumPy. Las bibliotecas locales se compilan de nuevo. No se necesitan optimizadores. Las aserciones de Python son parte del verificador y deben estar activas.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.3.5
JOBS=4 bash exact/replay.sh
sha256sum -c SHA256SUMS
```

La segunda comprobación permite detectar si cambió algún archivo de datos al regenerarlo. Los registros de la ejecución local están en `logs/`. La salida de tareas paralelas puede imprimirse en otro orden. Si se usa `tee`, activar previamente `set -o pipefail`.

| Componente | Comprobación |
|---|---|
| `audit_prices12.py` | Segundo cálculo racional de los precios, de su normalización y de la proporcionalidad entre estratos. |
| `initial.py`, `reduce.py` | Seis cuadrículas, órbitas de las marcas y coincidencia de las 1 903 claves de la segunda fase. Recorren 1 900 ramas ordinarias y dos con proyecciones. Se separa la clave (29,2,207,47) para el cálculo final. |
| `finish12.py` | Las 868 familias de la última clave, con las posiciones de 135, 225 y, donde hace falta, las cuatro marcas de 49. La salida correcta incluye `unresolved []`. |
| `first_tables.py`, `replay_table.py` | Repiten los cálculos y exportan 12 + 18 + 1 900 + 89 filas. Cuando se agrupan casos con reservas distintas se escoge, en cada vértice, el mayor cociente por productos cruzados. Se admiten cambios de escala positivos por vértice. |
| `cruce_final.py`, `cruce12.py`, `peak_audit.py` | Controles por una segunda implementación de las capas y de la maximización. Comparten entradas, geometría y precios. Los tres vértices críticos se recalculan sin usar C++ para las cotas. Son controles puntuales. |
| `emit.py --check`, `assemble.py --check` | Verifican que los datos regenerados y el ensamblaje coinciden con los archivos Lean distribuidos. |

El perfil empleado en la prueba acaba en 29. Una comprobación auxiliar en `cruce_final.py` usa 37 como control. La lista de formas, las simetrías y la primera cota están en `soporte.py` y `capas.cpp`. Los cálculos de precios usan `verified_prices.grouped`. Los motores `rigor.py`, `pre.cpp` y `multirow.cpp` cubren los casos ordinarios. En la rama de 135 y 225 se usan `clipped.py`, `pre12.cpp` y `multirow12.cpp`, que recortan la masa de las dos primeras capas horizontales.

### 2. Reproducción en Lean

El proyecto fija Lean 4.28.0 y Mathlib en `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. En un sistema con elan y acceso a los repositorios y al caché de Mathlib, ejecutar desde la raíz del paquete:

```sh
cd Lean
lake update
lake exe cache get
lake env bash check_all.sh
```

Se compiló localmente por grupos con Mathlib ya disponible en LEAN_PATH. Se reutilizaron módulos compilados con fuentes idénticas para las dependencias. No se distribuyen binarios ni se ha probado la descarga de Lake en una máquina nueva. El script `check_all.sh` incluye los módulos de `batch.sh` y añade las tablas y los desarrollos posteriores. Los registros históricos `kernel.log` y `analytic.log` pertenecen a repeticiones parciales interrumpidas por consumo de memoria.

Para repetir las declaraciones locales en un único entorno después de compilar, ejecutar desde `Lean/` la orden `lake env bash ../checks/replay.sh`. El verificador [Replay.lean](checks/Replay.lean) importa las dependencias externas y usa la API de LeanChecker con nivel de confianza cero. Si dos módulos generan el mismo teorema auxiliar se exige igualdad de tipos y parámetros de universo y se vuelve a verificar cada prueba con un nombre distinto. Se rechazan axiomas locales y dependencias directas de `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool` y `Lean.ofReduceNat`. Se excluyen las declaraciones parciales o inseguras del recuento de declaraciones seguras. Los archivos de prueba no importan el verificador.

La verificación local cubrió 128 módulos distintos en tres tandas. Los registros de [93 módulos](logs/replay14.log), [23 módulos](logs/extra14.log) y [14 módulos](logs/last14.log) incluyen `Tail12` en las tres. Después de compilar, se pueden repetir en ese orden desde `Lean/` con `lake env bash ../checks/batches14.sh`. Cada tanda usa las dependencias compiladas de las anteriores. [check_logs14.py](checks/check_logs14.py) comprueba la cobertura de los registros. La revisión local reutilizó las dependencias ya instaladas. Las únicas dependencias axiomáticas comunicadas para los teoremas finales son `propext`, `Classical.choice` y `Quot.sound`.

## Cómo leer los certificados

El índice de una celda o posición empieza en cero. En `leaves.csv`, un −1 significa que esa marca no se necesita. La columna discount igual a uno indica una reevaluación con el descuento espacial adicional de 49. La reserva se mide en unidades de 1/120 000. El coste se mide en unidades de 1/10⁹. Para cada uno de los 140 vértices se debe cumplir

```text
120000 * coste < 1000000000 * reserva
```

Los archivos de tablas JSONL contienen por fila una clave, un vector de 140 costes y otro de 140 reservas. `Word12.lean` extrae cada par de un entero en base 2⁸⁰. Los 48 bits inferiores del dígito contienen el coste y los 32 restantes la reserva. `OddCoverAudit.count` cuenta las comparaciones. `OddCoverAudit.strict` demuestra la desigualdad para cada índice en cada fila. El cálculo se hace con `decide +kernel`.

| Máximo redondeado hacia arriba | Parámetros | Vértice | Coste | Reserva |
|---|---|---:|---:|---:|
| 0,999999980 | forma 3, ξ₇ = 187, v₀ = 49 | 39 | 9 120 124 813 | 1 094 415 |
| 0,999999610 | forma 2, ξ₇ = 207, v₀ = 47, celdas 3 y 11, ξ₄₉ = 263 | 15 | 10 368 279 288 | 1 244 194 |
| 0,999999610 | mismo caso con celdas 3 y 14, ξ₄₉ = 235 | 15 | 10 368 279 288 | 1 244 194 |

## Estado de la ruta de tablas externas

1. [Geometria14.md](note/Geometria14.md) describe la mezcla y la identidad de reserva. [Marcas14.md](note/Marcas14.md) describe la codificación de las posiciones principales por cofactor.
2. [Vertices14.md](note/Vertices14.md) explica el reordenamiento, la cota de la factura marginal y los dos criterios suficientes. [Slots14.lean](Lean/Slots14.lean) prueba la unicidad del cofactor de las etiquetas activas en una posición de la recursión.
3. Los generadores [reserve14.py](exact/reserve14.py) y [early14.py](exact/early14.py) se comprueban en el control rápido. [Reserva13.md](note/Reserva13.md) describe el estado histórico anterior a la verificación de las filas ordinarias en Lean.

## Archivos

La nota anterior de ocho páginas se encuentra en `note/Erdos7_rango10.pdf`. El suplemento `note/Detalle.md` detalla la comparación de indicadores, la agrupación por estratos, los subpesos en las celdas y los cambios de escala por vértice. El archivo `note/render.py` es opcional y reproduce la maquetación con las fuentes locales Lora, Inter y DejaVu, ReportLab, PyMuPDF y Matplotlib. La prueba aritmética y la formalización no dependen del programa de maquetación.
