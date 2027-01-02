# Erdős 7 · Coberturas impares y la cota de diez primos

**Estado de la prueba en Lean — parcial.** El objetivo es probar $\omega(Q)\ge10$ para toda familia finita de congruencias que cubre los enteros con módulos impares, distintos dos a dos y mayores que uno. Aquí $Q$ es el mínimo común múltiplo de los módulos. El enunciado global aún requiere una demostración de `OddCoverMixed.CoversLayouts OddCoverAudit.rows` o una condición suficiente para ella.

## Revisión 27 · Parte inicial demostrada

**Lean 4.28.0 acepta `Stage27.initial : OddCoverClosure23.Initial23` sin hipótesis en la extracción aislada.** Se cubren los 208 grupos independientes restantes, además del grupo cero de la revisión anterior, y las 15.275 comparaciones residuales con marca común. El cálculo masivo emplea `native_decide`, con `Lean.ofReduceBool` y `Lean.trustCompiler`.

En las etapas posteriores se comprobaron 44.240 cotas de la tarifa baja, 55.160 máximos de la tarifa 134 y las 21.768 comparaciones de descuento necesarias. La nueva prueba verifica que en las 55.476 posiciones con un cero auxiliar basta la tarifa máxima sin descuento.

**La cota de diez primos sigue abierta en Lean.** [Stage27](Lean/Stage27.lean) demuestra la parte inicial y conecta los resultados con las facturas históricas. [Last27](Lean/Last27.lean) precisa las tres verificaciones espaciales pendientes. Para la vía de la revisión 23 también se necesita el margen intermedio de la revisión 21 e integrar el teorema histórico de rango en el mismo entorno. La [nota de alcance y reproducción](note/Cierre27.md) detalla la reducción, la corrección de la tabla de descuentos y la base de confianza. Las revisiones anteriores describen el estado en cada etapa.

~~~bash
GENERATE_ONLY=1 COMMON_KERNEL27=1 bash checks/reproduce27.sh
JOBS=3 REPLAY=1 bash checks/reproduce27.sh
~~~

## Revisión 26 · Geometría local y tarifas posteriores

El kernel de Lean 4.28.0 comprueba el grupo inicial 0 completo, con las 108 capas, las dos ramas y las 39 tarifas en los 140 vértices. También verifica las 786.240 esquinas con marca común. Bajo las cotas independientes, quedan **15.275 comparaciones comunes**. Para las tres familias posteriores se certifican todas las colas y la correspondencia de claves. La tarifa 134 tiene además 1.400 cotas de máximos verificadas en diez claves intermedias.

El [teorema de comparación](Lean/Stage26.lean) conserva tres premisas. Quedan abiertas la geometría independiente de 208 grupos, la lista residual de marcas y las tarifas posteriores restantes. La [nota de alcance y reproducción](note/Cierre26.md) explica la conexión pendiente con `Initial23`, `Later21` y `rank_ten23`.

~~~bash
GENERATE_ONLY=1 bash checks/reproduce26.sh
JOBS=1 bash checks/reproduce26.sh
~~~

## Revisión 25 · Transporte geométrico y comparaciones posteriores

Lean 4.28.0 verificó la cobertura de los planes y el transporte de los máximos para las **3.999 sustituciones** de las tablas. También comprobó las sumas y los descuentos de las tres familias posteriores para **505.540 pares de origen** y su correspondencia con los campos de coste originales.

La [nota de alcance y reproducción](note/Cierre25.md) separa esas conclusiones de las cotas geométricas que faltan. Se comprobaron directamente las doce capas de profundidad vertical cero en seis vértices del grupo 0, con las 39 tarifas y ambas ramas. Para dos claves posteriores se verificó el término bajo de las 108 capas. Siguen abiertas las cotas locales generales y la integración con la cadena completa de Closure23.

~~~bash
JOBS=2 bash checks/reproduce25.sh
~~~

Se requieren Lean 4.28.0 y Mathlib en rutas absolutas de `LEAN_PATH`. Los [certificados](certificates) y las instrucciones para regenerarlos están incluidos.

## Revisión 24 · Prueba propuesta con verificación externa

El [manuscrito](note/Erdos7_Revision24.pdf) y su [fuente](note/Erdos7_Revision24.tex) presentan el argumento y los cálculos externos. Se adjuntan los verificadores [numérico](verify24.sh), [complementario](extra24.sh) y [de sumas en el kernel](kernel24.sh), junto con los detalles de la [marca común](note/Common24.md) y de [las comparaciones posteriores](note/Later24.md).

## Revisión 23 · Ambos bordes bajos y tres cofactores simultáneos

En una [compilación aislada](note/Cierre23.md), Lean 4.28.0 aceptó las **16 632 cotas de fila y columna** de la tarifa baja para los 504 grupos. Los [dos teoremas](Lean/EdgeFinal23.lean) tienen las firmas de los dos primeros campos de Initial21. El [registro de axiomas](logs/edges23.log) indica el alcance del control. Falta recompilar [Closure23](Lean/Closure23.lean) con todas las importaciones del proyecto.

Para las doce capas restantes con $v=0$, una [reducción de los máximos locales](note/Envelope23.md) conserva el incremento máximo de cada candidato en los 39 planos de precio. El recuento externo pasa de 8 504 204 a 764 011 términos del máximo interior. Las sumas iniciales conservan todas sus celdas.

Por otra vía, la [demostración escrita](note/Triple23.md) exige **tres cofactores distintos con al menos cuatro clases activas cada uno** en más de $3/200$ del plano comprimido. En más de $1/100$ del plano se pueden elegir los doce módulos con exponentes a lo sumo $(16,11,8,6,6,5,5,4,4)$ por orden de primo. La familia completa tiene exponentes arbitrarios. La [parte aritmética](note/TripleKernel23.md) se verificó en Lean. La parte probabilística sigue siendo escrita.

## Revisión 22 · Dos cofactores con cuatro clases activas cada uno

La [demostración escrita](note/Double22.md) obtiene una condición necesaria para una cobertura con a lo sumo nueve primos, con exponentes arbitrarios. En más de **1/30 del plano comprimido de bases 3 y 5** deben coincidir dos cofactores distintos con al menos cuatro clases activas cada uno. La pareja puede cambiar de punto a punto. Esta restricción refuerza la simultaneidad del resultado de la revisión 13.

[Lean](Lean/Double22.lean) comprueba la aritmética finita y un ejemplo que impide extender directamente la positividad de dos copias de Seijo a ocho primos exteriores. El [verificador en Python](exact/double22.py) reproduce las cotas por otra vía. El [registro](logs/double22.log) muestra los axiomas. La conexión probabilística está demostrada por escrito. La reducción formal del rango en esta revisión es [rank_ten21](Lean/Closure21.lean), con las dos premisas indicadas abajo.

## Revisión 21 · Cierre de las 96 capas con profundidad vertical positiva

El kernel verifica los máximos independientes para las **88 capas interiores y las 8 de fila** de cada continuación inicial. Se conservan las dos ramas y el redondeo individual de cada capa. [RowClose21](Lean/RowClose21.lean) demuestra que basta comprobar las **12 capas con $v=0$** contra el saldo del presupuesto. La [suma final](Lean/FinalSum21.lean) de los presupuestos está probada para los 504 grupos y sus 140 vértices.

[NeedCommon21](Lean/NeedCommon21.lean) da una razón concreta para mantener la selección de marcas comunes. En el grupo 2559, vértice 50 y rama 1, la relajación independiente rebasa el presupuesto por al menos **67 538 716** unidades. El [control externo](logs/reproduce21.log) verificó las 878 094 comparaciones restantes de la parte independiente y las 200 262 de marca común. Estas desigualdades aún requieren certificados en Lean.

El [balance matemático](note/Cierre21.md) y la [auditoría de tipos y axiomas](logs/audit21.log) identifican las premisas que conserva el [teorema de rango](Lean/Closure21.lean).

## Revisión 20 · Máximos por capa y presupuestos de mezcla

El kernel certifica las **5 402 040 desigualdades de mezcla** de los nuevos techos en [Flexible20](Lean/Flexible20.lean). Para obtener las cotas de continuación se puede mantener solo la rama común entre capas, salvo en **a lo sumo 2 808 de las 441 855 posiciones**. Los demás datos de la marca pueden variar por capa. [Reduced20](Lean/Reduced20.lean) prueba que esta relajación es suficiente si se pagan los costes resultantes.

La reducción exacta baja de 53 186 676 a [16 831 074 comparaciones exteriores](Lean/Compare20.lean). Al aprovechar los nuevos presupuestos quedan [a lo sumo 200 262 comparaciones con marca común](Lean/Charges20.lean), además de los máximos por capa. La tarifa baja pasa de 70 560 a [40 698 comparaciones](Lean/Low20.lean) y los registros posteriores de 495 180 a [474 908 posiciones](Lean/DirectCount20.lean).

El [balance de la revisión 20](note/Cierre20.md) distingue la reducción exacta de la relajación, detalla los cálculos pendientes y enlaza los controles. La [auditoría](logs/audit20.log) muestra las premisas de `rank_ten20`. La [comprobación externa](logs/reproduce20.log) regenera las propuestas de presupuestos y selecciones.

## Revisión 19 · Comparaciones locales de los 39 perfiles

[Positive19.lean](Lean/Positive19.lean) demuestra `PositiveTests r` para todo perfil de continuación. La prueba controla el redondeo para incrementos de cualquier longitud. [Boundary19.lean](Lean/Boundary19.lean) muestra por qué fallaría una regla de fusión más amplia con masas descontadas iguales.

La [reducción conjunta](Lean/Combined19.lean) conserva el coste inicial. Al combinar la sustitución de filas, el transporte del vértice y la concentración de columna y bloque, quedan **550 368 máximos y 53 186 676 comparaciones exteriores** frente a 792 540 y 221 911 200. La verificación de las cotas numéricas de esos máximos sigue pendiente. El [balance de la revisión 19](note/Cierre19.md) separa estos resultados del recuento experimental de 19 428 234 comparaciones.

[LeanChecker](logs/local19.log) revisó 398 declaraciones en 24 módulos nuevos. La [auditoría](logs/audit19.log) recoge las firmas y 30 consultas de axiomas. Los [controles externos](logs/reproduce19.log) prueban las desigualdades de celdas directamente en las tablas.

## Revisión 18 · 840 cotas altas y reducción de los costes pendientes

[SharpHigh18](Lean/SharpHigh18.lean) certifica los 840 máximos de la relajación de 24 clases para la tarifa alta inicial. Son cotas superiores demostradas del coste original sobre 280 marcas. [Discount18](Lean/Discount18.lean) reduce las tablas de continuación de 19 656 a 5 661 mediante igualdad exacta de precios. [Later18](Lean/Later18.lean) fija las comparaciones posteriores en los sitios correspondientes y agrupa los costes comunes de las 1 428 columnas secundarias seleccionadas.

El [balance de la revisión 18](note/Cierre18.md) detalla los resultados y las obligaciones restantes. El teorema [`rank_ten18`](Lean/Closure18.lean) aún exige dos premisas. La [reproducción externa](logs/reproduce18.log) contrasta las tablas reconstruidas y las podas propuestas. La [auditoría de Lean](logs/audit18.log) muestra el tipo del teorema y sus dependencias.

## Revisión 17 · Los precios y los máximos sobre las tablas

Lean demuestra las **187 cotas de perfiles y las 12 residuales**. El teorema [`OddCoverInteger.sparse17`](Lean/Rates17.lean) tiene tipo `Sparse16` sin argumentos. Para las doce residuales se obtuvo igualdad exacta. La [auditoría de tipos y axiomas](logs/audit17.log) incluye también la precisión de las tarifas y la hipótesis que queda en el teorema de rango.

El kernel demuestra en [GlobalCap17](Lean/GlobalCap17.lean) que **999 999 980** es el menor entero que domina los cocientes de los vectores suministrados en la escala de $10^{-9}$. El máximo corresponde a la forma 3, código de 7 igual a 187 y vértice inicial 49. Se verificaron 5 402 040 comparaciones de mezcla y otros 505 540 pares de coste y reserva. Las [ramas secundarias](Lean/Selected17.lean) tienen máximo 999 999 610 tras seleccionar los registros válidos. Sin la selección hay 74 columnas que superan uno.

**Sigue abierta la dominación de los costes internos.** [Inner17](Lean/Inner17.lean) especifica las comparaciones necesarias entre los costes que calcula la teoría y los numeradores de las tablas. [PriceCaps17](Lean/PriceCaps17.lean) las reformula para trabajar por capas y por tarifa. La [guía de la revisión 17](note/Cierre17.md) detalla los testigos, la selección de columnas y la reproducción. Véanse también [las mezclas](note/Mezclas17.md), [la optimalidad de los techos](note/Redondeo17.md) y [las cotas de la primera tarifa alta](note/Maximos17.md).

## Revisión 16 · Las 235 200 claves iniciales

La [repetición aritmética completa](logs/reproduce16.log) pasó para las 235 200 claves. Hay 40 698 representantes bajo las simetrías probadas en Lean. El mayor cociente redondeado hacia arriba en unidades de $10^{-9}$ fue **999 999 980**, exactamente el tope admitido. Ocurre en la forma 3, código de 7 igual a 187 y vértice inicial 49. El coste se comprueba con la misma regla en los 140 vértices residuales de cada caso.

| Tratamiento | Representantes | Claves originales | Mayor cociente redondeado |
|---|---:|---:|---:|
| Inicial, sin descuento | 19 694 | 110 180 | 0,999537074 |
| Inicial, con descuento de 7 | 18 892 | 112 838 | 0,999991505 |
| Intermedio | 209 | 1 089 | 0,999988013 |
| Con pesos | 1 900 | 11 063 | 0,999999980 |
| Con cortes o marcas de 49 | 3 | 30 | 0,999999610 |
| **Total** | **40 698** | **235 200** | **0,999999980** |

El kernel verifica la [reducción por simetrías](note/Particion16.md), la [cobertura exacta y los umbrales de los 40 695 registros directos](Lean/SummaryBridge16.lean) y la [selección en las 215 040 combinaciones de las tres claves especiales](note/Hojas16.md). También verifica los [tres términos de normalización](Lean/Offset16.lean), los [seis redondeos iniciales](Lean/FirstRates16.lean) y la anulación de 677 entradas de los perfiles.

En la revisión 16 el [tipo comprobado por Lean](logs/Sparse16.log) conservaba dos premisas. La revisión 17 demuestra la primera y reduce la segunda.

1. [Sparse16](Lean/Sparse16.lean) exigía demostrar 187 cotas racionales de perfiles y 12 residuales. La [comprobación externa](logs/book16.log) contrastó las fracciones con una segunda construcción de los precios.
2. [Checks16 rates16](Lean/Checks16.lean) exige obtener los cocientes de los registros a partir de las tarifas, los máximos espaciales y las reservas. La verificación de los umbrales de los cocientes declarados solo resuelve la comparación final.

$$
\mathrm{Sparse16}\land \mathrm{Checks16}(\mathrm{rates16})
\Rightarrow\mathrm{Primary15}\Rightarrow\mathrm{Direct14}
\Rightarrow\mathrm{Goal13}\Rightarrow\mathrm{CoversLayouts}(\mathrm{rows})
\Rightarrow\omega(Q)\ge10.
$$

La [guía de la prueba](note/Cierre16.md) separa cada obligación del kernel y el [método aritmético](note/Primary16.md) explica las cotas. En particular, el filtro inicial solo interpola la cota gruesa. Tomar el mínimo de dos cotas convexas antes de interpolar carecería de justificación.

## Revisión 15 · La cota por perfiles

El kernel aceptó [vertex_full](Lean/Certificate15.lean). Para cualquier asignación de las posiciones de la tabla compacta, este lema acota cada coste de vértice conservando las marcas de 7 y 49. El resto se reduce a 27 perfiles normalizados y 12 perfiles residuales. La [nota de cofactores](note/Cofactores15.md) detalla la prueba y la [nota espacial](note/Espacial15.md) explica cómo se acotan los máximos.

$$
\mathrm{Primary15}\Rightarrow\mathrm{Certificate15}\Rightarrow\mathrm{Direct14}
\Rightarrow\mathrm{Goal13}\Rightarrow\mathrm{CoversLayouts}(\mathrm{rows})
\Rightarrow\omega(Q)\ge10.
$$

En la revisión 15, el [tipo del teorema](logs/Primary15.log) conserva la hipótesis `Primary15`. La revisión 16 reduce esta hipótesis a los dos controles anteriores. [Join15.lean](Lean/Join15.lean) demuestra también que `Vertices14` implica `Direct14`.

| Comprobación | Alcance |
|---|---|
| [Base de precios](Lean/Basis15.lean) | Identidad exacta con 39 perfiles de continuación y pesos no negativos. Las potencias de 7 se contabilizan aparte. |
| [Recurrencia](Lean/Completed15.lean) | Suma de los pesos con 16 cantidades de posiciones y tres estados de exponentes por nivel. Incluye las colas geométricas. |
| [Claves iniciales](Lean/Primary15.lean) | Un certificado de primera etapa cubre todos los cortes y todas las marcas de 49 para la misma clave. |
| [Control aritmético externo](logs/profiles15.log) | Coincidieron los 3 936 coeficientes redondeados y 49 200 valores de precio. La reconstrucción espacial externa se añadió en la revisión 16. |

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

El [teorema de rango de la revisión 21](Lean/Closure21.lean) conserva dos premisas.

$$
(\mathrm{Initial21}\land\mathrm{Later21})
\Rightarrow (\mathrm{Costs20}(\mathrm{proposed20})\land\mathrm{Later20})
\Rightarrow \mathrm{Primary15}\Rightarrow\mathrm{Direct14}
\Rightarrow\mathrm{Goal13}\Rightarrow\mathrm{CoversLayouts}(\mathrm{rows})
\Rightarrow \omega(Q)\ge10.
$$

1. La revisión 23 verifica los dos bordes en aislamiento. Para la primera premisa faltan las 200 262 comparaciones con marca común y las 878 094 comparaciones independientes de profundidad vertical cero. El [ensamblaje con Initial21](Lean/Closure23.lean) aún requiere compilación integral.
2. La segunda premisa exige 21 000 comparaciones intermedias, 253 988 ordinarias y 199 920 posiciones secundarias. En las intermedias se han certificado los interiores de ambas tarifas centrales y las esquinas de la baja. Queda comparar las cuentas completas.

## Reproducción

Las instrucciones de la [revisión 23](note/Cierre23.md) distinguen el control aislado y el que depende del árbol completo de la revisión 21. Véanse también los controles de [máximos](note/Envelope23.md) y [cofactores](note/TripleKernel23.md).

Las revisiones 18 a 21 reutilizan los datos de la 17. Desde la raíz se pueden reconstruir los controles externos y compilar los módulos con los siguientes comandos.

```sh
bash checks/reproduce18.sh
bash checks/reproduce19.sh
bash checks/reproduce20.sh
bash checks/reproduce21.sh
cd Lean
lake env bash check_all.sh
```

Con los módulos ya compilados, `lake env bash ../checks/batches21.sh` desde `Lean` repite la verificación de los módulos nuevos. Para ver solo las firmas y axiomas usar `lake env bash ../checks/audit21.sh`. Los scripts correspondientes de la revisión anterior son `batches20.sh` y `audit20.sh`.

La [regeneración de la revisión 17](logs/reproduce17.log) pasó desde una copia separada de las fuentes. La [comprobación del módulo final](logs/entry17.log) incluye los nombres de los teoremas principales. La revisión 17 añade tres órdenes. La reconstrucción externa requiere las dependencias del apartado 1. Las otras dos usan las compilaciones del apartado 2.

```sh
bash checks/reproduce17.sh
cd Lean
lake env bash ../checks/audit17.sh
lake env bash ../checks/batches17.sh
```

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
JOBS=4 bash checks/reproduce16.sh
python3 exact/book16.py --check
# Repetición histórica adicional
JOBS=4 bash exact/replay.sh
sha256sum -c SHA256SUMS
```

La segunda comprobación permite detectar si cambió algún archivo de datos al regenerarlo. Los registros de la ejecución local están en `logs/`. La salida de tareas paralelas puede imprimirse en otro orden. Si se usa `tee`, activar previamente `set -o pipefail`.

| Componente | Comprobación |
|---|---|
| `audit_prices12.py` | Segundo cálculo racional de los precios, de su normalización y de la proporcionalidad entre estratos. |
| [profiles15.py](exact/profiles15.py) | Contrasta la recurrencia de tres estados con los precios usados en las 41 filas de cada parámetro. |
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

En la revisión 17 se compilaron los 346 módulos del proyecto por grupos con Mathlib ya disponible en LEAN_PATH. Para reducir el uso de memoria, el procedimiento de reproducción utiliza un hilo por defecto. No se distribuyen binarios ni se ha probado la descarga de Lake en una máquina nueva. El script `check_all.sh` incluye los módulos de `batch.sh` y añade las tablas y los desarrollos posteriores. Los registros históricos `kernel.log` y `analytic.log` pertenecen a repeticiones parciales interrumpidas por consumo de memoria.

Para repetir las declaraciones locales en un único entorno después de compilar, ejecutar desde `Lean/` la orden `lake env bash ../checks/replay.sh`. El verificador [Replay.lean](checks/Replay.lean) importa las dependencias externas y usa la API de LeanChecker con nivel de confianza cero. Si dos módulos generan el mismo teorema auxiliar se exige igualdad de tipos y parámetros de universo y se vuelve a verificar cada prueba con un nombre distinto. Se rechazan axiomas locales y dependencias directas de `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool` y `Lean.ofReduceNat`. Se excluyen las declaraciones parciales o inseguras del recuento de declaraciones seguras. Los archivos de prueba no importan el verificador.

Las seis tandas históricas cubrieron 254 módulos distintos. La revisión 17 vuelve a comprobar los 92 módulos nuevos y la sustitución de `TerminalReserve13` por la prueba rápida del mismo enunciado. Los ocho registros corresponden a [mezclas](logs/packed17.log), [vectores](logs/vectors17.log), [predecesores](logs/sharp17.log), [enlaces](logs/links17.log), [máximos iniciales](logs/worst17.log), [capas](logs/peaks17.log), [precios](logs/rates17.log) y [ensamblaje](logs/last17.log). El control rápido verifica la cobertura de los registros archivados. Para comprobar las declaraciones desde sus fuentes hay que compilar y repetir las pruebas.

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
