# Detalles de la reducción a tablas

Este suplemento se refiere a la ruta de tablas del PDF. La revisión posterior, las pruebas de recorte y la situación actual se describen en [Margen13.md](Margen13.md).

Este suplemento precisa los pasos de la nota que todavía requieren trabajo para una formalización integral. Usa la numeración del PDF. El certificado aritmético no sustituye estos argumentos.

## 1. Pasar de las clases a las marcas

Una caja se especifica por las profundidades en los nueve ejes y por un prefijo en cada eje. La preimagen por las inyecciones de alfabetos conserva todas las profundidades de las cajas no vacías. En particular, al fijar un cofactor n de los siete últimos ejes, para cada par de profundidades (i,j) en los dos primeros hay como máximo una caja.

Cada prefijo del plano de 3 y 5 que no se haya colocado se puede introducir como marca ficticia. Para los módulos que sólo usan 3 y 5, las supresiones ficticias reducen el conjunto donde se aplicará la condición necesaria. Para n > 1, las marcas ficticias aumentan las cuentas de incidencias. Es importante conservar a la vez las posiciones de las marcas ficticias usadas en más de una fórmula. Así, la posición de la marca de 49 que entra en el descuento debe ser la misma que se usa en la proyección sobre la fila de 49.

Después de borrar 3, 9, 5, 15 y 45, el bloque de 15 ocupa la columna 0 de una de las ramas. Las cinco filas y los siete bloques restantes tienen celdas activas. Para clasificar la posición de 45 sólo importan la rama y si su columna es cero. Si cae en la rama de 15, su columna debe ser distinta de cero. Para cada una de las dos ramas elegibles de 15 hay tres opciones. Las permutaciones se prolongan por identidad sobre las partes de las palabras que no se han fijado. Las marcas ya borradas no se reutilizan en la estimación.

## 2. El producto conservado dentro de cada celda

En una celda, los puntos supervivientes tras retirar las franjas son un producto. Sea X la unión de prefijos horizontales retirados en esa celda. Si su longitud real es menor que x, se toma una función de peso entre 0 y 1, nula en X, con integral 1−x. Por ejemplo, basta una constante en el complemento de X. La construcción vertical es análoga y se multiplican ambos pesos. Esto evita imponer la divisibilidad de los denominadores 2 y 4 a tamaños de alfabetos impares. Sobre cada prefijo adicional de profundidad u queda a lo sumo la menor entre su longitud original y la longitud total superviviente.

En un plano finito de dimensiones $3^{a+3}$ y $5^{b+2}$ cada celda tiene $E=15\cdot 3^a5^b$ puntos. Se puede tomar como U el producto conservado en cada celda antes de retirar las cajas mixtas restantes, reunido sobre las celdas. Se incorpora el subpeso de cada punto a los tres pesos de la mezcla. La pérdida por las cajas mixtas es estrictamente menor que $E B_i$, porque el plano es finito. Esta cantidad es exactamente el término que se resta en el lema plane_bound.

## 3. Comparación de indicadores

Sea una medida finita de masa M. Sean $I_1,\ldots,I_s$ indicadores cuyas integrales están acotadas por $M\ge q_1\ge\cdots\ge q_s\ge0$. Para incrementos $c_i\ge0$ y una función convexa creciente F, pongamos $T_i=\sum_{j\le i}c_j$. Se tiene punto a punto

$$F\!\left(b+\sum_i c_i I_i\right)\le
F(b)+\sum_i I_i\big(F(b+T_i)-F(b+T_{i-1})\big).$$

En efecto, si el indicador i vale uno su incremento se maximiza al activar todos los anteriores. Tras integrar se obtiene la expresión para indicadores anidados con masas $q_i$. Cuando sólo se conoce una cota para M se requiere además $F(b)\ge0$. Si varios términos dependen del mismo prefijo de profundidad, el argumento permite que se activen a la vez aunque sus prefijos fueran incompatibles. Esta relajación sólo aumenta el mayorante.

Para el coste en un primo p, el argumento se aplica primero a la última coordenada anterior, condicionalmente a su historia. En la comparación resultante, cada valor de la profundidad anidada tiene un peso independiente de esa historia. Para cada valor fijado quedan una bisagra convexa y cargas no negativas en los indicadores de las coordenadas restantes. Se puede repetir hasta 7. En 7 el descuento sólo depende de la celda observada, y las cotas de profundidad positiva no cambian. Sobre las dos coordenadas del plano se aplica el mismo argumento a cada coste local dentro del producto conservado. Las posiciones de todos los módulos están fijadas antes de esta operación.

## 4. Constante, normalización y factores que no se observan

En una realización de las profundidades anidadas precedentes, el número de divisores posibles es $m=\prod_{r<p}(1+T_r)$. La probabilidad de supervivencia de un divisor d es el producto de las probabilidades de sus umbrales. En el estrato ordinario

$$\mathbb E(m-K)_+=\mathbb E m-K+\sum_{j=1}^{K-1}(K-j)\Pr(m=j).$$

El miembro derecho exige sólo primeros momentos y los estados finitos con $m<K$. Descontar el átomo cero en 7 sólo puede disminuir la parte constante, que es no negativa. Se utiliza la misma cota constante ordinaria para todas las celdas. La normalización por $1-d_k$ se hace por separado para cada k, antes de mezclar con los pesos de celda.

Para cada primo actual p se distinguen los términos d = 1 y d igual a un primo anterior. Los demás se distribuyen entre los umbrales j de las bisagras y los dos estratos de 7. Para justificar el agrupamiento con mezcla de topes, fijemos un estrato s y un umbral j. Para cualquier término restante concreto, incluyendo la potencia del primo actual, su coeficiente tiene la forma

$$\rho_{p,d,e,j,s}\,\frac{\Pr_k(s)}{1-d_k}.$$

La cantidad $\rho$ es no negativa e independiente de k. Al condicionar en el estrato positivo, la ley de $T_7$ es $6/7^t$ para $t\ge1$. En el estrato cero esta profundidad es determinista. Las demás leyes y los topes posteriores no varían. Se incluye en $\rho$ la masa $(p-1)/p^e$ de la potencia actual y el denominador de la etapa. La transmisión espacial multiplica por $\gamma_{k,s'}$ en la celda $s'$ sólo para el estrato cero. Por tanto cada término del grupo tiene la misma función de coste espacial salvo un múltiplo no negativo independiente de la celda. La suma está acotada por la suma de esos múltiplos por el máximo sobre una colocación común. Esta proporcionalidad es lo que permite maximizar después de mezclar los topes.

La etapa de 7 va aparte. La primera potencia tiene masa 6/7 y todas las posteriores juntas 1/7. Dentro de este segundo grupo, la potencia 49 tiene masa relativa 6/7. La proyección de la página 7 se deduce de esta segunda descomposición.

## 5. Vértices, redondeo y poda

Fijadas las posiciones, las capas recortadas se interpolan antes de las maximizaciones. Para cada cofactor y cada cuádrupla primaria, las dos aplicaciones de Jensen proporcionan dos mayorantes del mismo coste. Su mínimo después de sumar las capas es válido. El índice de la celda del 45n se mantiene en todas las capas del segundo mayorante. Las tablas redondeadas sólo se usan después del argumento de convexidad. No se requiere que los valores redondeados sigan siendo convexos.

Si B es la mejor segunda cota, ya combinada con la primera, entre las colocaciones recorridas, una posición que tiene primera cota a lo sumo B no puede aumentar el máximo. En una fila que requiere créditos por posición se recorren todas. Si un vértice ya satisface la desigualdad con la primera cota se permite detener el refinamiento, y las filas no visitadas no generan créditos.

En las filas de la primera fase que agrupan reservas distintas, sean $(A_i,B_i)$ los valores del caso particular y $(C_i,D_i)$ el par retenido en cada vértice. Las reservas son positivas y se verifica $A_i D_i\le C_i B_i$. El factor $B_i/D_i$ aplicado a los dos componentes del par retenido devuelve exactamente la reserva del caso y domina su coste. Se multiplica por el coeficiente de interpolación y, según corresponda, por E o E/75. Un factor diferente por vértice no cambia los pesos de celda, fijados previamente.

La cuenta de la cola se puede aplicar primero a cada extensión rectangular finita tras mayorar las masas recortadas por las masas sin recorte. Todas las sumas originales de costes son no negativas. La cota no depende de las alturas, por lo que se conserva al tomar el supremo de las extensiones. No se usa una altura máxima universal.

## 6. Punto exacto donde termina la verificación formal

El paso todavía abierto es construir para cada disposición los datos de Realization y demostrar sus desigualdades a partir de las transformaciones anteriores. El teorema strict trata los enteros codificados. El teorema plane_bound da una desigualdad necesaria para cualquier cobertura sobre un conjunto preparado. El teorema rank_ten_of_realization combina ambos bajo la hipótesis de construcción universal. Ninguno de ellos demuestra por sí mismo que el programa de cálculo implementa las estimaciones de este suplemento.
